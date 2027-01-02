import Arena.Spec
import Arena.Proof

/-!
# Arena.Audit (Verifier-Generated Type & Axiom Binding Module)
Enforces in the Lean kernel that `Arena.Proof.main_solution` has exact type
`Arena.Spec.Target` and prints kernel axiom dependencies.
-/

namespace Arena.Audit

theorem _arena_target_0 : Arena.Spec.Target := Arena.Proof.main_solution

#check @Arena.Proof.main_solution
#print axioms _arena_target_0
#print axioms Arena.Proof.main_solution

end Arena.Audit
