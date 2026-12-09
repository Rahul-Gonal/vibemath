CXX := clang++
CXXFLAGS := -std=c++23 -O3 -march=native -Wall -Wextra -Werror -pthread
ASAN_FLAGS := -std=c++23 -O2 -g -fno-omit-frame-pointer -fsanitize=address,undefined -Wall -Wextra -Werror -pthread
PYTHON ?= .venv/bin/python
SYS_PYTHON ?= python3

BUILD_DIR := build
RESULTS_DIR := results

ORACLE_LIB := $(BUILD_DIR)/liboracle40.dylib
ORACLE_ASAN_LIB := $(BUILD_DIR)/liboracle40_asan.dylib
TABU_BIN := $(BUILD_DIR)/engine_40_tabu
TABU_ASAN_BIN := $(BUILD_DIR)/engine_40_tabu_asan

.PHONY: all asan test prescreen cut-sweep clean

all: $(ORACLE_LIB) $(TABU_BIN)

asan: $(ORACLE_ASAN_LIB) $(TABU_ASAN_BIN)

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

$(RESULTS_DIR):
	mkdir -p $(RESULTS_DIR)

$(ORACLE_LIB): src/oracle_40.cpp src/oracle_40.hpp | $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -shared -fPIC src/oracle_40.cpp -o $(ORACLE_LIB)

$(ORACLE_ASAN_LIB): src/oracle_40.cpp src/oracle_40.hpp | $(BUILD_DIR)
	$(CXX) $(ASAN_FLAGS) -shared -fPIC src/oracle_40.cpp -o $(ORACLE_ASAN_LIB)

$(TABU_BIN): src/engine_40_tabu.cpp src/oracle_40.cpp src/oracle_40.hpp | $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) src/engine_40_tabu.cpp src/oracle_40.cpp -o $(TABU_BIN)

$(TABU_ASAN_BIN): src/engine_40_tabu.cpp src/oracle_40.cpp src/oracle_40.hpp | $(BUILD_DIR)
	$(CXX) $(ASAN_FLAGS) src/engine_40_tabu.cpp src/oracle_40.cpp -o $(TABU_ASAN_BIN)

test: all asan
	$(SYS_PYTHON) verifier/verify_40.py --self-test
	$(PYTHON) tests/test_suite.py

prescreen: all | $(RESULTS_DIR)
	$(PYTHON) src/cegar_40.py --n-min 12 --n-max 13 --slack 0 --workers 8 --out-json $(RESULTS_DIR)/cegar_n12_13_s0.json
	$(PYTHON) src/cegar_40.py --n 14 --slack 0 --workers 8 --timeout 300 --out-json $(RESULTS_DIR)/cegar_n14_s0.json
	./$(TABU_BIN) --n-min 14 --n-max 32 --threads 8 --steps 2000 --restarts 3 --python $(PYTHON) --out $(RESULTS_DIR)/pareto_wow40.json

cut-sweep: all | $(RESULTS_DIR)
	$(PYTHON) src/cegar_40.py --n-min 12 --n-max 18 --slack 0 --cut-sweep --workers 8 --out-json $(RESULTS_DIR)/cut_sweep_n12_18_s0.json

clean:
	rm -rf $(BUILD_DIR)
