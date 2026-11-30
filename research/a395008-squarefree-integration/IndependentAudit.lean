import IntegratedSquarefree
example : ∀ {n : ℕ}, 1258 < n → Squarefree n → n % 8 ≠ 7 → n % 3 = 2 →
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ n = x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*n :=
  @A395008Squarefree.exact_two_mod_three
#print axioms threeSquaresNat
#print axioms A395008Squarefree.exact_two_mod_three
