import PublishedThreeSquares
import Squarefree3

/-- The n ≡ 2 (mod 3) class of H1 in PR #128726. -/
theorem A395008Squarefree.exact_two_mod_three {n : ℕ}
    (hsize : 1258 < n) (hsf : Squarefree n) (h8 : n % 8 ≠ 7) (hm : n % 3 = 2) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ n = x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*n :=
  A395008Squarefree.squarefree_two_mod_three threeSquaresNat hsf (by omega) h8 hm
