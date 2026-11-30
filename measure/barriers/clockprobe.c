/*
 * clockprobe: where a thread at QoS user-interactive runs, and at what
 * clock, right before a timed process starts.
 *
 *   clockprobe [SAMPLES]
 *
 * Each sample times 1,600,000 dependent `add` instructions (one per cycle
 * on Apple cores, so adds per ns estimate the core clock in GHz) and reads
 * the CPU number before and after (pthread_cpu_number_np). Prints one line
 * of samples "CPU:GHz", with CPU the number read after the sample. On the
 * M4, CPUs 0-5 form the efficiency cluster and 6-9 the performance cluster
 * (ioreg -p IODeviceTree -n cpus).
 */
#include <pthread.h>
#include <pthread/qos.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static double ghz(void)
{
	uint64_t x = 0, n = 200000;
	uint64_t t0 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
	for (uint64_t i = 0; i < n; i++)
		__asm__ volatile("add %0, %0, #1\n\tadd %0, %0, #1\n\tadd %0, %0, #1\n\tadd %0, %0, #1\n\t"
				 "add %0, %0, #1\n\tadd %0, %0, #1\n\tadd %0, %0, #1\n\tadd %0, %0, #1"
				 : "+r"(x));
	uint64_t t1 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
	return (double)(n * 8) / (double)(t1 - t0);
}

int main(int argc, char **argv)
{
	pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
	int samples = argc > 1 ? atoi(argv[1]) : 8;
	for (int s = 0; s < samples; s++) {
		size_t c = 0;
		double g = ghz();
		pthread_cpu_number_np(&c);
		printf("%s%zu:%.2f", s ? " " : "", c, g);
	}
	printf("\n");
	return 0;
}
