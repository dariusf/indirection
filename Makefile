all:
	cd Indirection && lake build
	cd ProgramLogic && lake exe cache get && lake build
	cd Examples && lake build
