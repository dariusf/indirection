.PHONY: build all

build:
	cd Indirection && lake build
	cd ProgramLogic && lake build && lake test
	cd Examples && lake build

all:
	cd ProgramLogic && lake exe cache get
	$(MAKE) build
