# Makefile do ARA 376 — Linguagens formais e autômatos em Coq.
# Usa ~/coq-ara376 (extração local) se existir; senão, coqc do PATH.

COQC_LOCAL := $(HOME)/coq-ara376/usr/bin/coqc
ifneq ($(wildcard $(COQC_LOCAL)),)
COQC := $(COQC_LOCAL)
else
COQC ?= coqc
endif

.PHONY: build test demo grafico serve clean

build: build/ara376-bin

build/ara376-bin: src/Automatos.v src/Main.v src/main.ml bin/ara376
	./bin/ara376 --version > /dev/null

test: build
	sh tests/testes.sh

demo: build
	./bin/ara376 demo

grafico: build
	./bin/ara376 grafico > assets/grafico.svg

serve: build
	python3 src/servidor.py 3760

clean:
	rm -rf build src/*.vo src/*.vos src/*.vok src/*.glob .lia.cache src/.lia.cache src/.*.aux src/main.cmi src/main.cmx src/main.o
