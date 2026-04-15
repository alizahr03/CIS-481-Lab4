#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <pthread.h>
#include <semaphore.h>
#include <string.h>
#include <time.h>

#define NUM_CARS 8
#define NUM_DIRS 4
#define NUM_ZONES 4

#define STOP_USEC 2000000
#define LEFT_SEC 5
#define STRAIGHT_SEC 4
#define RIGHT_SEC 3

typedef struct _directions
{
    char dir_original;
    char dir_target;
} directions;

typedef struct
{
    int cid;
    double arrival_time;
    directions path;
    int lane;
    int ticket;
    long seq;
    int zones[3];
    int zone_count;
    int cross_seconds;
} car_t;

typedef struct
{
    pthread_mutex_t lock;
    pthread_cond_t cv;
    int owner_dir;
    int users;
} zone_t;

enum
{
    DIR_UP = 0,
    DIR_DOWN = 1,
    DIR_RIGHT = 2,
    DIR_LEFT = 3
};

enum
{
    Z_NW = 0,
    Z_NE = 1,
    Z_SE = 2,
    Z_SW = 3
};

static car_t cars[NUM_CARS] = {
    {1, 1.1, {'^', '^'}, 0, 0, 0, {0}, 0, 0},
    {2, 2.2, {'^', '^'}, 0, 0, 0, {0}, 0, 0},
    {3, 3.3, {'^', '<'}, 0, 0, 0, {0}, 0, 0},
    {4, 4.4, {'v', 'v'}, 0, 0, 0, {0}, 0, 0},
    {5, 5.5, {'v', '>'}, 0, 0, 0, {0}, 0, 0},
    {6, 6.6, {'^', '^'}, 0, 0, 0, {0}, 0, 0},
    {7, 7.7, {'>', '^'}, 0, 0, 0, {0}, 0, 0},
    {8, 8.8, {'<', '^'}, 0, 0, 0, {0}, 0, 0}};

static zone_t zones[NUM_ZONES];
static sem_t front_sem[NUM_DIRS];

static pthread_mutex_t state_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t state_cv = PTHREAD_COND_INITIALIZER;

static int issued_ticket[NUM_DIRS] = {0, 0, 0, 0};
static int next_ticket[NUM_DIRS] = {1, 1, 1, 1};
static int front_waiting[NUM_DIRS] = {0, 0, 0, 0};
static long front_seq[NUM_DIRS] = {0, 0, 0, 0};
static long global_seq = 0;
static struct timespec start_ts;

static int zone_cmp(const void *a, const void *b)
{
    int x = *(const int *)a;
    int y = *(const int *)b;
    return x - y;
}

static double now_seconds(void)
{
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (now.tv_sec - start_ts.tv_sec) +
           (now.tv_nsec - start_ts.tv_nsec) / 1000000000.0;
}

static void sleep_until(double target_seconds)
{
    for (;;)
    {
        double remain = target_seconds - now_seconds();
        if (remain <= 0.0)
        {
            break;
        }
        useconds_t chunk = (useconds_t)(remain * 1000000.0);
        if (chunk > 200000)
        {
            chunk = 200000;
        }
        usleep(chunk);
    }
}

static int lane_from_char(char c)
{
    switch (c)
    {
    case '^':
        return DIR_UP;
    case 'v':
        return DIR_DOWN;
    case '>':
        return DIR_RIGHT;
    case '<':
        return DIR_LEFT;
    default:
        fprintf(stderr, "Bad direction: %c\n", c);
        exit(1);
    }
}

static char left_target(char orig)
{
    switch (orig)
    {
    case '^':
        return '<';
    case 'v':
        return '>';
    case '>':
        return '^';
    case '<':
        return 'v';
    default:
        return '?';
    }
}

static char right_target(char orig)
{
    switch (orig)
    {
    case '^':
        return '>';
    case 'v':
        return '<';
    case '>':
        return 'v';
    case '<':
        return '^';
    default:
        return '?';
    }
}

static void set_path_info(car_t *c)
{
    char orig = c->path.dir_original;
    char targ = c->path.dir_target;
    c->lane = lane_from_char(orig);

    if (orig == targ)
    {
        c->cross_seconds = STRAIGHT_SEC;
        switch (orig)
        {
        case '^':
            c->zones[0] = Z_SE;
            c->zones[1] = Z_NE;
            c->zone_count = 2;
            break;
        case 'v':
            c->zones[0] = Z_NW;
            c->zones[1] = Z_SW;
            c->zone_count = 2;
            break;
        case '>':
            c->zones[0] = Z_SW;
            c->zones[1] = Z_SE;
            c->zone_count = 2;
            break;
        case '<':
            c->zones[0] = Z_NE;
            c->zones[1] = Z_NW;
            c->zone_count = 2;
            break;
        }
    }
    else if (targ == left_target(orig))
    {
        c->cross_seconds = LEFT_SEC;
        switch (orig)
        {
        case '^':
            c->zones[0] = Z_SE;
            c->zones[1] = Z_SW;
            c->zones[2] = Z_NW;
            c->zone_count = 3;
            break;
        case 'v':
            c->zones[0] = Z_SW;
            c->zones[1] = Z_SE;
            c->zone_count = 2;
            break;
        case '>':
            c->zones[0] = Z_SW;
            c->zones[1] = Z_NW;
            c->zones[2] = Z_NE;
            c->zone_count = 3;
            break;
        case '<':
            c->zones[0] = Z_NE;
            c->zones[1] = Z_SE;
            c->zones[2] = Z_SW;
            c->zone_count = 3;
            break;
        }
    }
    else if (targ == right_target(orig))
    {
        c->cross_seconds = RIGHT_SEC;
        switch (orig)
        {
        case '^':
            c->zones[0] = Z_SE;
            c->zone_count = 1;
            break;
        case 'v':
            c->zones[0] = Z_NW;
            c->zone_count = 1;
            break;
        case '>':
            c->zones[0] = Z_SW;
            c->zone_count = 1;
            break;
        case '<':
            c->zones[0] = Z_NE;
            c->zone_count = 1;
            break;
        }
    }
    else
    {
        fprintf(stderr, "U-turn or invalid move for car %d: (%c %c)\n",
                c->cid, orig, targ);
        exit(1);
    }

    qsort(c->zones, c->zone_count, sizeof(int), zone_cmp);
}

static void acquire_zone(int zid, int dir)
{
    zone_t *z = &zones[zid];
    pthread_mutex_lock(&z->lock);
    while (z->owner_dir != -1 && z->owner_dir != dir)
    {
        pthread_cond_wait(&z->cv, &z->lock);
    }
    if (z->owner_dir == -1)
    {
        z->owner_dir = dir;
    }
    z->users++;
    pthread_mutex_unlock(&z->lock);
}

static void release_zone(int zid)
{
    zone_t *z = &zones[zid];
    pthread_mutex_lock(&z->lock);
    z->users--;
    if (z->users == 0)
    {
        z->owner_dir = -1;
        pthread_cond_broadcast(&z->cv);
    }
    pthread_mutex_unlock(&z->lock);
}

static int earlier_waiting_other_stop(long myseq, int mylane)
{
    for (int i = 0; i < NUM_DIRS; i++)
    {
        if (i == mylane)
        {
            continue;
        }
        if (front_waiting[i] && front_seq[i] < myseq)
        {
            return 1;
        }
    }
    return 0;
}

static void print_event(const char *msg, const car_t *c)
{
    printf("Time %.1f: Car %d (%c %c) %s\n",
           now_seconds(), c->cid, c->path.dir_original, c->path.dir_target, msg);
    fflush(stdout);
}

static void *Car(void *arg)
{
    car_t *c = (car_t *)arg;

    sleep_until(c->arrival_time);

    pthread_mutex_lock(&state_lock);
    c->ticket = ++issued_ticket[c->lane];
    c->seq = ++global_seq;
    pthread_mutex_unlock(&state_lock);

    print_event("arriving", c);

    usleep(STOP_USEC);

    pthread_mutex_lock(&state_lock);
    while (c->ticket != next_ticket[c->lane])
    {
        pthread_cond_wait(&state_cv, &state_lock);
    }
    pthread_mutex_unlock(&state_lock);

    sem_wait(&front_sem[c->lane]);

    pthread_mutex_lock(&state_lock);
    front_waiting[c->lane] = 1;
    front_seq[c->lane] = c->seq;
    while (earlier_waiting_other_stop(c->seq, c->lane))
    {
        pthread_cond_wait(&state_cv, &state_lock);
    }
    pthread_mutex_unlock(&state_lock);

    for (int i = 0; i < c->zone_count; i++)
    {
        acquire_zone(c->zones[i], c->lane);
    }

    pthread_mutex_lock(&state_lock);
    front_waiting[c->lane] = 0;
    next_ticket[c->lane]++;
    pthread_cond_broadcast(&state_cv);
    pthread_mutex_unlock(&state_lock);

    sem_post(&front_sem[c->lane]);

    print_event("crossing", c);
    sleep(c->cross_seconds);

    for (int i = c->zone_count - 1; i >= 0; i--)
    {
        release_zone(c->zones[i]);
    }

    print_event("exiting", c);
    return NULL;
}

int main(void)
{
    pthread_t tids[NUM_CARS];

    clock_gettime(CLOCK_MONOTONIC, &start_ts);

    for (int i = 0; i < NUM_ZONES; i++)
    {
        pthread_mutex_init(&zones[i].lock, NULL);
        pthread_cond_init(&zones[i].cv, NULL);
        zones[i].owner_dir = -1;
        zones[i].users = 0;
    }

    for (int i = 0; i < NUM_DIRS; i++)
    {
        sem_init(&front_sem[i], 0, 1);
    }

    for (int i = 0; i < NUM_CARS; i++)
    {
        set_path_info(&cars[i]);
    }

    for (int i = 0; i < NUM_CARS; i++)
    {
        if (pthread_create(&tids[i], NULL, Car, &cars[i]) != 0)
        {
            perror("pthread_create");
            return 1;
        }
    }

    for (int i = 0; i < NUM_CARS; i++)
    {
        pthread_join(tids[i], NULL);
    }

    for (int i = 0; i < NUM_DIRS; i++)
    {
        sem_destroy(&front_sem[i]);
    }

    return 0;
}