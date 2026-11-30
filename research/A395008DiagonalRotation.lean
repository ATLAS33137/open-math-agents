import Lean
import A395008TwentyFive

namespace A395008DiagonalRotation
open A395008TwentyFive

private theorem ordered {m p x y z L U : Nat} (hzy : z ≤ y) (hyx : y ≤ x)
    (hv : m*p^2 = x^2+y^2+z^2) (hl : L*p ≤ 30*z) (hu : 30*x ≤ U*p)
    (hw : 148*(U-L)^2 ≤ 81*900*m) : Narrow (m*p^2) := by
  refine ⟨x,y,z,hzy,hyx,hv,?_⟩
  have hgap : 30*(x-z) ≤ (U-L)*p := by
    rw [Nat.sub_mul]
    omega
  have hs := Nat.pow_le_pow_left hgap 2
  have hs' := Nat.mul_le_mul_left 148 hs
  have hfinal := Nat.mul_le_mul_right (p^2) hw
  grind

private theorem sortBox {m p x y z L U : Nat}
    (hv : m*p^2 = x^2+y^2+z^2) (hl : ∀ t ∈ [x,y,z], L*p ≤ 30*t)
    (hu : ∀ t ∈ [x,y,z], 30*t ≤ U*p) (hw : 148*(U-L)^2 ≤ 81*900*m) :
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
/-- The rows of the scaled rotation are cyclic permutations of (-D,B,C).
The two identities give equal norms and pairwise orthogonality. -/
theorem diagonal {m D B C p : Nat} (hm : m ∈ [1, 5, 10, 13, 25, 37, 58, 85, 91, 130, 157, 235, 307, 357, 397, 445, 802, 1258])
    (hn : D^2+B^2+C^2 = p^2) (ho : B*C = D*B+D*C)
    (hd : 9*p ≤ 30*D) (hD : 30*D ≤ 11*p)
    (hb : 19*p ≤ 30*B) (hB : 30*B ≤ 21*p)
    (hc : 19*p ≤ 30*C) (hC : 30*C ≤ 21*p) : Narrow (m*p^2) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have sub0 : (1*C)-(0)+(0) = (1*C) := by omega
    have sub1 : (1*B)-(0)+(0) = (1*B) := by omega
    have sub2 : (1*D)-(0)+(0) = (1*D) := by omega
    apply sortBox (x := (1*C)-(0)) (y := (1*B)-(0)) (z := (1*D)-(0)) (L := 9) (U := 21)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (2*C)-(1*B)+(1*B) = (2*C) := by omega
    have sub1 : (1*D+2*B)-(0)+(0) = (1*D+2*B) := by omega
    have sub2 : (2*D+1*C)-(0)+(0) = (2*D+1*C) := by omega
    apply sortBox (x := (2*C)-(1*B)) (y := (1*D+2*B)-(0)) (z := (2*D+1*C)-(0)) (L := 17) (U := 53)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (3*C)-(1*B)+(1*B) = (3*C) := by omega
    have sub1 : (1*D+3*B)-(0)+(0) = (1*D+3*B) := by omega
    have sub2 : (3*D+1*C)-(0)+(0) = (3*D+1*C) := by omega
    apply sortBox (x := (3*C)-(1*B)) (y := (1*D+3*B)-(0)) (z := (3*D+1*C)-(0)) (L := 36) (U := 74)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (3*C)-(2*B)+(2*B) = (3*C) := by omega
    have sub1 : (2*D+3*B)-(0)+(0) = (2*D+3*B) := by omega
    have sub2 : (3*D+2*C)-(0)+(0) = (3*D+2*C) := by omega
    apply sortBox (x := (3*C)-(2*B)) (y := (2*D+3*B)-(0)) (z := (3*D+2*C)-(0)) (L := 15) (U := 85)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (5*C)-(0)+(0) = (5*C) := by omega
    have sub1 : (5*B)-(0)+(0) = (5*B) := by omega
    have sub2 : (5*D)-(0)+(0) = (5*D) := by omega
    apply sortBox (x := (5*C)-(0)) (y := (5*B)-(0)) (z := (5*D)-(0)) (L := 45) (U := 105)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (6*C)-(1*B)+(1*B) = (6*C) := by omega
    have sub1 : (1*D+6*B)-(0)+(0) = (1*D+6*B) := by omega
    have sub2 : (6*D+1*C)-(0)+(0) = (6*D+1*C) := by omega
    apply sortBox (x := (6*C)-(1*B)) (y := (1*D+6*B)-(0)) (z := (6*D+1*C)-(0)) (L := 73) (U := 137)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (7*C)-(3*B)+(3*B) = (7*C) := by omega
    have sub1 : (3*D+7*B)-(0)+(0) = (3*D+7*B) := by omega
    have sub2 : (7*D+3*C)-(0)+(0) = (7*D+3*C) := by omega
    apply sortBox (x := (7*C)-(3*B)) (y := (3*D+7*B)-(0)) (z := (7*D+3*C)-(0)) (L := 70) (U := 180)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (9*C)-(2*B)+(2*B) = (9*C) := by omega
    have sub1 : (2*D+9*B)-(0)+(0) = (2*D+9*B) := by omega
    have sub2 : (9*D+2*C)-(0)+(0) = (9*D+2*C) := by omega
    apply sortBox (x := (9*C)-(2*B)) (y := (2*D+9*B)-(0)) (z := (9*D+2*C)-(0)) (L := 119) (U := 211)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (1*D+9*C)-(3*B)+(3*B) = (1*D+9*C) := by omega
    have sub1 : (3*D+9*B)-(1*C)+(1*C) = (3*D+9*B) := by omega
    have sub2 : (9*D+1*B+3*C)-(0)+(0) = (9*D+1*B+3*C) := by omega
    apply sortBox (x := (1*D+9*C)-(3*B)) (y := (3*D+9*B)-(1*C)) (z := (9*D+1*B+3*C)-(0)) (L := 117) (U := 203)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (11*C)-(3*B)+(3*B) = (11*C) := by omega
    have sub1 : (3*D+11*B)-(0)+(0) = (3*D+11*B) := by omega
    have sub2 : (11*D+3*C)-(0)+(0) = (11*D+3*C) := by omega
    apply sortBox (x := (11*C)-(3*B)) (y := (3*D+11*B)-(0)) (z := (11*D+3*C)-(0)) (L := 146) (U := 264)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (2*D+12*C)-(3*B)+(3*B) = (2*D+12*C) := by omega
    have sub1 : (3*D+12*B)-(2*C)+(2*C) = (3*D+12*B) := by omega
    have sub2 : (12*D+2*B+3*C)-(0)+(0) = (12*D+2*B+3*C) := by omega
    apply sortBox (x := (2*D+12*C)-(3*B)) (y := (3*D+12*B)-(2*C)) (z := (12*D+2*B+3*C)-(0)) (L := 183) (U := 247)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (1*D+15*C)-(3*B)+(3*B) = (1*D+15*C) := by omega
    have sub1 : (3*D+15*B)-(1*C)+(1*C) = (3*D+15*B) := by omega
    have sub2 : (15*D+1*B+3*C)-(0)+(0) = (15*D+1*B+3*C) := by omega
    apply sortBox (x := (1*D+15*C)-(3*B)) (y := (3*D+15*B)-(1*C)) (z := (15*D+1*B+3*C)-(0)) (L := 211) (U := 329)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (3*D+17*C)-(3*B)+(3*B) = (3*D+17*C) := by omega
    have sub1 : (3*D+17*B)-(3*C)+(3*C) = (3*D+17*B) := by omega
    have sub2 : (17*D+3*B+3*C)-(0)+(0) = (17*D+3*B+3*C) := by omega
    apply sortBox (x := (3*D+17*C)-(3*B)) (y := (3*D+17*B)-(3*C)) (z := (17*D+3*B+3*C)-(0)) (L := 267) (U := 333)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (2*D+17*C)-(8*B)+(8*B) = (2*D+17*C) := by omega
    have sub1 : (8*D+17*B)-(2*C)+(2*C) = (8*D+17*B) := by omega
    have sub2 : (17*D+2*B+8*C)-(0)+(0) = (17*D+2*B+8*C) := by omega
    apply sortBox (x := (2*D+17*C)-(8*B)) (y := (8*D+17*B)-(2*C)) (z := (17*D+2*B+8*C)-(0)) (L := 173) (U := 407)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (3*D+18*C)-(8*B)+(8*B) = (3*D+18*C) := by omega
    have sub1 : (8*D+18*B)-(3*C)+(3*C) = (8*D+18*B) := by omega
    have sub2 : (18*D+3*B+8*C)-(0)+(0) = (18*D+3*B+8*C) := by omega
    apply sortBox (x := (3*D+18*C)-(8*B)) (y := (8*D+18*B)-(3*C)) (z := (18*D+3*B+8*C)-(0)) (L := 201) (U := 429)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (3*D+20*C)-(6*B)+(6*B) = (3*D+20*C) := by omega
    have sub1 : (6*D+20*B)-(3*C)+(3*C) = (6*D+20*B) := by omega
    have sub2 : (20*D+3*B+6*C)-(0)+(0) = (20*D+3*B+6*C) := by omega
    apply sortBox (x := (3*D+20*C)-(6*B)) (y := (6*D+20*B)-(3*C)) (z := (20*D+3*B+6*C)-(0)) (L := 281) (U := 429)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (3*D+28*C)-(3*B)+(3*B) = (3*D+28*C) := by omega
    have sub1 : (3*D+28*B)-(3*C)+(3*C) = (3*D+28*B) := by omega
    have sub2 : (28*D+3*B+3*C)-(0)+(0) = (28*D+3*B+3*C) := by omega
    apply sortBox (x := (3*D+28*C)-(3*B)) (y := (3*D+28*B)-(3*C)) (z := (28*D+3*B+3*C)-(0)) (L := 366) (U := 564)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide
  · have sub0 : (5*D+33*C)-(12*B)+(12*B) = (5*D+33*C) := by omega
    have sub1 : (12*D+33*B)-(5*C)+(5*C) = (12*D+33*B) := by omega
    have sub2 : (33*D+5*B+12*C)-(0)+(0) = (33*D+5*B+12*C) := by omega
    apply sortBox (x := (5*D+33*C)-(12*B)) (y := (12*D+33*B)-(5*C)) (z := (33*D+5*B+12*C)-(0)) (L := 420) (U := 730)
    · grind
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · decide

/-- An explicit nonplanar quaternion (u,v,v,v) supplies the scaled
rotation. The size condition places its coefficients in the proved box. -/
theorem fromThreeSquares {m u v : Nat} (hm : m ∈ [1,5,10,13,25,37,58,85,91,130,157,235,307,357,397,445,802,1258])
    (hs : 25*u ≤ v) : Narrow (m*(u^2+3*v^2)^2) := by
  let r := u^2
  let s := u*v
  let t := v^2
  have hr : 25*r ≤ s := by
    have h := Nat.mul_le_mul_left u hs
    dsimp [r,s]; grind
  have ht : 25*s ≤ t := by
    have h := Nat.mul_le_mul_right v hs
    dsimp [s,t]; grind
  have hsquare : s^2 = r*t := by dsimp [r,s,t]; grind
  have he : t-r+r = t := by omega
  have hf : 2*t-2*s+2*s = 2*t := by omega
  apply diagonal (D := t-r) (B := 2*t+2*s) (C := 2*t-2*s) (p := r+3*t) hm
  · grind
  · grind
  all_goals omega

theorem missedPrime8431 {m : Nat} (hm : m ∈ [1,5,10,13,25,37,58,85,91,130,157,235,307,357,397,445,802,1258]) :
    Narrow (m*8431^2) := fromThreeSquares (u := 2) (v := 53) hm (by decide)

private theorem noSmallFactor : ∀ d : Fin 92, 2 ≤ d.val → 8431 % d.val ≠ 0 := by decide +kernel

/-- A direct primality certificate for the displayed parameter. -/
theorem prime8431Factors (d e : Nat) (h : d*e = 8431) : d=1 ∨ e=1 := by
  by_cases hd : d ≤ 91
  · by_cases h2 : 2 ≤ d
    · have hn := noSmallFactor ⟨d,by omega⟩ h2
      exact False.elim (hn (Nat.mod_eq_zero_of_dvd ⟨e,h.symm⟩))
    · rcases (show d=0 ∨ d=1 by omega) with rfl | hd
      · simp at h
      · exact Or.inl hd
  · by_cases he : e ≤ 91
    · by_cases h2 : 2 ≤ e
      · have hn := noSmallFactor ⟨e,by omega⟩ h2
        exact False.elim (hn (Nat.mod_eq_zero_of_dvd ⟨d,by rw [Nat.mul_comm]; exact h.symm⟩))
      · rcases (show e=0 ∨ e=1 by omega) with rfl | he
        · simp at h
        · exact Or.inr he
    · have hle := Nat.mul_le_mul (show 92 ≤ d by omega) (show 92 ≤ e by omega)
      omega

#print axioms fromThreeSquares
#print axioms missedPrime8431
#print axioms prime8431Factors
end A395008DiagonalRotation
