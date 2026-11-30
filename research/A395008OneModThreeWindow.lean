import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Linarith

namespace A395008Window

def Target (n : ℕ) : Prop :=
  ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ n = x^2 + y^2 + z^2 ∧ 148*(x-z)^2 ≤ 81*n

private theorem ordered {n x y z : ℕ} (hzy : z ≤ y) (hyx : y ≤ x)
    (hn : n = x^2+y^2+z^2) (hx : 148*x^2 ≤ 81*n) : Target n :=
  ⟨x,y,z,hzy,hyx,hn,le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le x z) 2)) hx⟩

/-- A coordinate in the central window suffices for every two-square completion. -/
theorem of_window {n u m : ℕ} (hn : n = u^2 + m)
    (hlo : 67*n ≤ 148*u^2) (hhi : 148*u^2 ≤ 81*n)
    (hfac : ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m)) : Target n := by
  obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_iff.mpr hfac
  have ha : 148*a^2 ≤ 81*n := by omega
  have hb : 148*b^2 ≤ 81*n := by omega
  rcases le_total u a with hu|hu <;> rcases le_total a b with ht|ht <;> rcases le_total u b with hv|hv
  all_goals first
    | exact ordered (x := a) (y := b) (z := u) (by omega) (by omega) (by omega) ha
    | exact ordered (x := a) (y := u) (z := b) (by omega) (by omega) (by omega) ha
    | exact ordered (x := b) (y := a) (z := u) (by omega) (by omega) (by omega) hb
    | exact ordered (x := b) (y := u) (z := a) (by omega) (by omega) (by omega) hb
    | exact ordered (x := u) (y := a) (z := b) (by omega) (by omega) (by omega) hhi
    | exact ordered (x := u) (y := b) (z := a) (by omega) (by omega) (by omega) hhi

end A395008Window
