CFLAGS ?= -O2
# The tables must not depend on whether the compiler fuses a multiply-add.
CFLAGS += -std=c11 -Wall -Wextra -Wpedantic -ffp-contract=off
CPPFLAGS += -D_POSIX_C_SOURCE=200809L -Itools

BIN := build/bin
TOOLS := \
	barriers-exits barriers-selection barriers-summarize barriers-variants \
	bench-pass-pooled bench-pass-size bench-pass-summarize \
	calldepth checker-report compare-fp-status crosscheck-verdicts \
	crosscheck-writes exitseq \
	mmx-epilogue mmx-mode mmx-writes reject-paths rename-exports \
	sweep-entries sweep-exits sweep-summary

.PHONY: tools clean
tools: $(TOOLS:%=$(BIN)/%)

$(BIN)/barriers-exits:       barriers/exits.c
$(BIN)/barriers-selection:   barriers/selection.c barriers/rounds.c barriers/rounds.h
$(BIN)/barriers-summarize:   barriers/summarize.c barriers/rounds.c barriers/rounds.h
$(BIN)/barriers-variants:    barriers/variants.c
$(BIN)/bench-pass-pooled:    cost/bench-pass-pooled.c cost/rounds.c cost/rounds.h
$(BIN)/bench-pass-size:      cost/bench-pass-size.c
$(BIN)/bench-pass-summarize: cost/bench-pass-summarize.c cost/rounds.c cost/rounds.h
$(BIN)/calldepth:            checker/calldepth.c
$(BIN)/checker-report:       checker/report.c
$(BIN)/compare-fp-status:    residue/compare-fp-status.c
$(BIN)/crosscheck-verdicts:  libjade-sweep/verdicts.c
$(BIN)/crosscheck-writes:    libjade-sweep/writes.c
$(BIN)/exitseq:              equivalence/exitseq.c
$(BIN)/mmx-epilogue:         x87/mmx_epilogue.c
$(BIN)/mmx-mode:             libjade-sweep/mmx_mode.c libjade-sweep/walk.c libjade-sweep/walk.h
$(BIN)/mmx-writes:           x87/mmx_writes.c
$(BIN)/reject-paths:         libjade-sweep/reject_paths.c libjade-sweep/walk.c libjade-sweep/walk.h
$(BIN)/rename-exports:       tools/rename.c
$(BIN)/sweep-entries:        libjade-sweep/entries.c
$(BIN)/sweep-exits:          libjade-sweep/exits.c
$(BIN)/sweep-summary:        libjade-sweep/summary.c

$(TOOLS:%=$(BIN)/%): tools/util.c tools/util.h
	@mkdir -p $(BIN)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ $(filter %.c,$^)

clean:
	rm -rf build/bin
