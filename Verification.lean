module

import MultipleRecurrence

/-!
# Transitive axiom audit

Run `lake env lean Verification.lean` after `lake build`.
The first declaration is the Palomar target. The others expose the three
steps used to assemble its proof in Solution.lean.
-/

#print axioms MultilinearJumps.multilinear_jump_inequality
#print axioms MultilinearJumps.multilinear_jump_inequality_of_oneIncreaseStatement
#print axioms MultilinearJumps.oneIncrease_of_separation
#print axioms MultilinearJumps.Nilseq.n_sep
