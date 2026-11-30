import Lean
import A395008TwentyFive

namespace A395008Moment
open A395008TwentyFive

private theorem twoEqualAMGM (a b : Nat) : 27*a^2*b ≤ (2*a+b)^3 := by
  by_cases h : a ≤ b
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ a by omega)
    grind

theorem narrow_of_moment {n x y z : Nat} (hzy : z ≤ y) (hyx : y ≤ x)
    (hn : n = x^2+y^2+z^2) (hm : n^3 ≤ 256*(x*y*z)^2) : Narrow n := by
  refine ⟨x,y,z,hzy,hyx,hn,?_⟩
  apply Classical.byContradiction
  intro bad
  have hde : n = (x-z)^2+(2*x*z+y^2) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show z ≤ x by omega)
    have hdiff : x-z = t := by omega
    rw [hdiff]; grind
  have hs : 148*(2*x*z+y^2) < 67*n := by omega
  have hc := Nat.pow_lt_pow_left hs (by decide : 3 ≠ 0)
  have hg := Nat.mul_le_mul_left (148^3) (twoEqualAMGM (x*z) (y^2))
  have he : (148*(2*x*z+y^2))^3 = 148^3*(2*(x*z)+y^2)^3 := by grind
  have ha : 148^3*(27*(x*z)^2*y^2) = (148^3*27)*(x*y*z)^2 := by grind
  have hb : (67*n)^3 = 67^3*n^3 := by grind
  rw [he,hb] at hc
  rw [ha] at hg
  omega

abbrev Triple := Nat × Nat × Nat
def moment (v : Triple) : Nat := (v.1*v.2.1*v.2.2)^2

/-- Strict mean bound ensures a nonempty shell and one narrow triple. -/
theorem narrow_of_shell {n : Nat} {shell : List Triple}
    (geometry : ∀ v ∈ shell, v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1 ∧ n=v.1^2+v.2.1^2+v.2.2^2)
    (mean : shell.length*n^3 < 256*(shell.map moment).sum) : Narrow n := by
  suffices h : ∃ v ∈ shell, n^3 ≤ 256*moment v by
    obtain ⟨v,hv,hm⟩ := h
    obtain ⟨hzy,hyx,hn⟩ := geometry v hv
    exact narrow_of_moment hzy hyx hn hm
  clear geometry
  induction shell with
  | nil => simp at mean
  | cons v vs ih =>
    by_cases h : n^3 ≤ 256*moment v
    · exact ⟨v,by simp,h⟩
    · have h' : vs.length*n^3 < 256*(vs.map moment).sum := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.map_cons,
          List.sum_cons, Nat.mul_add] at mean
        omega
      obtain ⟨w,hw,hm⟩ := ih h'
      exact ⟨w,by simp [hw],hm⟩

/-- The exact denominator-cleared checks are respectively
1/27+2/55+1/105 < 1/12 and 1/256 < 1/105−1/192. -/
theorem error_budget : 12*(55*105+2*27*105+27*55) < 27*55*105 ∧
    105*192 < 256*(192-105) := by decide

/-- The averaged spectral error is at most one 192nd of the norm cubed.
This denominator-cleared implication needs no real analysis. -/
theorem narrow_of_spectral_error {n : Nat} {shell : List Triple} (nonempty : 0 < shell.length)
    (pos : 0 < n)
    (geometry : ∀ v ∈ shell, v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1 ∧ n=v.1^2+v.2.1^2+v.2.2^2)
    (error : 192*(shell.length*n^3) ≤ 192*105*(shell.map moment).sum + 105*(shell.length*n^3)) :
    Narrow n := by
  apply narrow_of_shell geometry
  have hpos := Nat.mul_pos nonempty (Nat.pow_pos pos (n := 3))
  omega

#print axioms narrow_of_spectral_error
#print axioms error_budget
end A395008Moment
