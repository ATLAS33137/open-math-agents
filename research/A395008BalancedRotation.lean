import Lean
import A395008TwentyFive

namespace A395008BalancedRotation
open A395008TwentyFive

private theorem ordered {m p x y z L U : Nat} (hzy : z ≤ y) (hyx : y ≤ x)
    (hv : m*p^2 = x^2+y^2+z^2) (hl : L*p ≤ 5*z) (hu : 5*x ≤ U*p)
    (hw : 148*(U-L)^2 ≤ 81*25*m) : Narrow (m*p^2) := by
  refine ⟨x,y,z,hzy,hyx,hv,?_⟩
  have hgap : 5*(x-z) ≤ (U-L)*p := by
    rw [Nat.sub_mul]
    omega
  have hs := Nat.pow_le_pow_left hgap 2
  have hs' := Nat.mul_le_mul_left 148 hs
  have hfinal := Nat.mul_le_mul_right (p^2) hw
  grind

private theorem sortBox {m p x y z L U : Nat}
    (hv : m*p^2 = x^2+y^2+z^2) (hl : ∀ t ∈ [x,y,z], L*p ≤ 5*t)
    (hu : ∀ t ∈ [x,y,z], 5*t ≤ U*p) (hw : 148*(U-L)^2 ≤ 81*25*m) :
    Narrow (m*p^2) := by
  have hx := hl x (by simp); have hy := hl y (by simp); have hz := hl z (by simp)
  have Hx := hu x (by simp); have Hy := hu y (by simp); have Hz := hu z (by simp)
  by_cases hxy : x ≤ y <;> by_cases hxz : x ≤ z <;> by_cases hyz : y ≤ z <;>
    first | omega
          | exact ordered (x := x) (y := y) (z := z) (by omega) (by omega) (by grind) hz Hx hw
          | exact ordered (x := x) (y := z) (z := y) (by omega) (by omega) (by grind) hy Hx hw
          | exact ordered (x := y) (y := x) (z := z) (by omega) (by omega) (by grind) hz Hy hw
          | exact ordered (x := y) (y := z) (z := x) (by omega) (by omega) (by grind) hx Hy hw
          | exact ordered (x := z) (y := x) (z := y) (by omega) (by omega) (by grind) hy Hz hw
          | exact ordered (x := z) (y := y) (z := x) (by omega) (by omega) (by grind) hx Hz hw
/-- For every listed multiplier other than 1 the same Pythagorean
certificate suffices. Neither primality nor a lower cutoff is required. -/
theorem balanced {m A B p : Nat} (hm : m ∈ [5,10,13,25,37,58,85,91,130,157,235,307,357,397,445,802,1258])
    (hcircle : A^2+B^2 = p^2)
    (ha : 3*p ≤ 5*A) (hA : 5*A ≤ 4*p)
    (hb : 3*p ≤ 5*B) (hB : 5*B ≤ 4*p) : Narrow (m*p^2) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hdiff : 2*B-0*A+0*A = 2*B := by omega
    apply sortBox (x := 2*A+0*B) (y := 2*B-0*A) (z := 1*p) (L := 5) (U := 8)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 3*B-0*A+0*A = 3*B := by omega
    apply sortBox (x := 3*A+0*B) (y := 3*B-0*A) (z := 1*p) (L := 5) (U := 12)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 3*B-0*A+0*A = 3*B := by omega
    apply sortBox (x := 3*A+0*B) (y := 3*B-0*A) (z := 2*p) (L := 9) (U := 12)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 4*B-0*A+0*A = 4*B := by omega
    apply sortBox (x := 4*A+0*B) (y := 4*B-0*A) (z := 3*p) (L := 12) (U := 16)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 6*B-0*A+0*A = 6*B := by omega
    apply sortBox (x := 6*A+0*B) (y := 6*B-0*A) (z := 1*p) (L := 5) (U := 24)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 7*B-0*A+0*A = 7*B := by omega
    apply sortBox (x := 7*A+0*B) (y := 7*B-0*A) (z := 3*p) (L := 15) (U := 28)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 7*B-0*A+0*A = 7*B := by omega
    apply sortBox (x := 7*A+0*B) (y := 7*B-0*A) (z := 6*p) (L := 21) (U := 30)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 9*B-1*A+1*A = 9*B := by omega
    apply sortBox (x := 9*A+1*B) (y := 9*B-1*A) (z := 3*p) (L := 15) (U := 40)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 9*B-0*A+0*A = 9*B := by omega
    apply sortBox (x := 9*A+0*B) (y := 9*B-0*A) (z := 7*p) (L := 27) (U := 36)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 11*B-0*A+0*A = 11*B := by omega
    apply sortBox (x := 11*A+0*B) (y := 11*B-0*A) (z := 6*p) (L := 30) (U := 44)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 15*B-1*A+1*A = 15*B := by omega
    apply sortBox (x := 15*A+1*B) (y := 15*B-1*A) (z := 3*p) (L := 15) (U := 64)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 15*B-1*A+1*A = 15*B := by omega
    apply sortBox (x := 15*A+1*B) (y := 15*B-1*A) (z := 9*p) (L := 41) (U := 64)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 16*B-1*A+1*A = 16*B := by omega
    apply sortBox (x := 16*A+1*B) (y := 16*B-1*A) (z := 10*p) (L := 44) (U := 68)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 18*B-3*A+3*A = 18*B := by omega
    apply sortBox (x := 18*A+3*B) (y := 18*B-3*A) (z := 8*p) (L := 40) (U := 84)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 18*B-0*A+0*A = 18*B := by omega
    apply sortBox (x := 18*A+0*B) (y := 18*B-0*A) (z := 11*p) (L := 54) (U := 72)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 21*B-0*A+0*A = 21*B := by omega
    apply sortBox (x := 21*A+0*B) (y := 21*B-0*A) (z := 19*p) (L := 63) (U := 95)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have hdiff : 27*B-0*A+0*A = 27*B := by omega
    apply sortBox (x := 27*A+0*B) (y := 27*B-0*A) (z := 23*p) (L := 81) (U := 115)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide

private theorem axisBound {u p : Nat} (h : 15*u ≤ 11*p) :
    148*u^2 ≤ 81*p^2 := by
  have hh := Nat.pow_le_pow_left h 2
  have hs := Nat.mul_le_mul_left 148 hh
  grind

/-- If the larger leg also satisfies this slightly tighter bound, the
first exceptional multiplier is certified by the same circle point. -/
theorem allFamilies {m A B p : Nat} (hm : m ∈ [1,5,10,13,25,37,58,85,91,130,157,235,307,357,397,445,802,1258])
    (hcircle : A^2+B^2 = p^2) (ha : 3*p ≤ 5*A) (hb : 3*p ≤ 5*B)
    (hA : 15*A ≤ 11*p) (hB : 15*B ≤ 11*p) : Narrow (m*p^2) := by
  rcases List.mem_cons.mp hm with rfl | hm
  · simp only [Nat.one_mul]
    by_cases h : A ≤ B
    · exact ⟨B,A,0,by omega,h,by grind,by simpa using axisBound hB⟩
    · exact ⟨A,B,0,by omega,by omega,by grind,by simpa using axisBound hA⟩
  · exact balanced hm hcircle ha (by omega) hb (by omega)

#print axioms balanced
#print axioms allFamilies
end A395008BalancedRotation
