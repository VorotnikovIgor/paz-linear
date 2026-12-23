module

import MatrixLength
meta import Lean.Util.CollectAxioms

#print axioms MatrixLength.length_le_linear
#print axioms MatrixLength.length_le_of_dim_le_33
#print axioms MatrixLength.length_le_of_odd_dim_le_43

-- Reject any axiom outside the three standard ones printed above.
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let theorems := #[``MatrixLength.length_le_linear,
    ``MatrixLength.length_le_of_dim_le_33,
    ``MatrixLength.length_le_of_odd_dim_le_43]
  for thm in theorems do
    for ax in ← Lean.collectAxioms thm do
      unless allowed.contains ax do
        throwError "{thm} depends on an unexpected axiom {ax}"
