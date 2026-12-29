.PHONY: build all tutorial serve-tutorial

build:
	cd Indirection && lake build
	cd ProgramLogic && lake build && lake test
	cd Examples && lake build

all:
	cd ProgramLogic && lake exe cache get
	$(MAKE) build

tutorial:
	cd Examples && lake build :literateHtml
	cd Examples && lake exe verso-serve .lake/build/literate-html
