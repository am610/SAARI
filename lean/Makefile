# Convenience Makefile inside lean/ delegating to the repository-root Makefile

.DEFAULT_GOAL := verify

%:
	@$(MAKE) -C .. lean-$@

verify:
	@$(MAKE) -C .. lean-verify

build:
	@$(MAKE) -C .. lean-build

axioms:
	@$(MAKE) -C .. lean-axioms

cache:
	@$(MAKE) -C .. lean-cache

clean:
	@$(MAKE) -C .. lean-clean

rebuild:
	@$(MAKE) -C .. lean-rebuild

stats:
	@$(MAKE) -C .. lean-stats

help:
	@$(MAKE) -C .. help
