/* A fixed set of jobs run on any number of threads: what a test checks depends on its jobs only,
 * never on how many threads run them.
 *
 * pool_run(jobs, size, njobs, threads, fn) calls fn on each of the njobs elements of size bytes of
 * the array jobs, from at most `threads` threads (at least 1), each taking the next job not yet
 * taken. pool_share(n, i, njobs) is job i's part of n items split into njobs near-equal parts.
 */
#ifndef MATHRI_TEST_POOL_H
#define MATHRI_TEST_POOL_H

#include <pthread.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

/* The jobs a test splits a sample into: enough for the widest machine to keep every thread busy. */
#define POOL_JOBS 64

typedef struct {
  char *jobs;
  size_t size;
  int njobs, next;
  void *(*fn)(void *);
  pthread_mutex_t mu;
} pool_t;

static inline void *pool_worker(void *arg) {
  pool_t *p = arg;
  for (;;) {
    pthread_mutex_lock(&p->mu);
    int i = p->next++;
    pthread_mutex_unlock(&p->mu);
    if (i >= p->njobs) return NULL;
    p->fn(p->jobs + (size_t)i * p->size);
  }
}

static inline void pool_run(void *jobs, size_t size, int njobs, int threads, void *(*fn)(void *)) {
  pool_t p = {.jobs = jobs, .size = size, .njobs = njobs, .next = 0, .fn = fn};
  pthread_mutex_init(&p.mu, NULL);
  if (threads > njobs) threads = njobs;
  if (threads < 1) threads = 1;
  pthread_t *th = malloc(sizeof *th * (size_t)threads);
  for (int i = 0; i < threads; i++) pthread_create(&th[i], NULL, pool_worker, &p);
  for (int i = 0; i < threads; i++) pthread_join(th[i], NULL);
  free(th);
  pthread_mutex_destroy(&p.mu);
}

static inline uint64_t pool_share(uint64_t n, int i, int njobs) {
  return n * (uint64_t)(i + 1) / (uint64_t)njobs - n * (uint64_t)i / (uint64_t)njobs;
}

#endif
