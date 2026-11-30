import Lean

namespace A395008TwentyFive

def Narrow (n : Nat) : Prop :=
  ∃ x y z : Nat, z ≤ y ∧ y ≤ x ∧ n = x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*n

theorem scaleFive {n : Nat} (h : Narrow n) : Narrow (25*n) := by
  obtain ⟨x,y,z,hzy,hyx,hn,hw⟩ := h
  refine ⟨5*x,5*y,5*z,by omega,by omega,?_,?_⟩
  · rw [hn]
    grind
  · have hd : 5*x-5*z = 5*(x-z) := by omega
    rw [hd]
    have h := Nat.mul_le_mul_left 25 hw
    grind

theorem smallOdd {p : Nat} (hlo : 9 ≤ p) (hhi : p ≤ 35) (ho : p%2 = 1) :
    Narrow (25*p^2) := by
  have casesP : p = 9 ∨ p = 11 ∨ p = 13 ∨ p = 15 ∨ p = 17 ∨ p = 19 ∨ p = 21 ∨ p = 23 ∨ p = 25 ∨ p = 27 ∨ p = 29 ∨ p = 31 ∨ p = 33 ∨ p = 35 := by omega
  rcases casesP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨29,28,20,by decide,by decide,by decide,by decide⟩
  · exact ⟨35,30,30,by decide,by decide,by decide,by decide⟩
  · exact ⟨48,36,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨48,45,36,by decide,by decide,by decide,by decide⟩
  · exact ⟨60,45,40,by decide,by decide,by decide,by decide⟩
  · exact ⟨69,50,42,by decide,by decide,by decide,by decide⟩
  · exact ⟨65,64,52,by decide,by decide,by decide,by decide⟩
  · exact ⟨70,66,63,by decide,by decide,by decide,by decide⟩
  · exact ⟨80,75,60,by decide,by decide,by decide,by decide⟩
  · exact ⟨86,77,70,by decide,by decide,by decide,by decide⟩
  · exact ⟨87,84,80,by decide,by decide,by decide,by decide⟩
  · exact ⟨105,90,70,by decide,by decide,by decide,by decide⟩
  · exact ⟨100,100,85,by decide,by decide,by decide,by decide⟩
  · exact ⟨112,105,84,by decide,by decide,by decide,by decide⟩

/-- The full exceptional family m=25 follows from the family m=1.
The only local assumption on p is oddness. -/
theorem twentyFive_from_one {p : Nat} (ho : p%2 = 1) (hsize : 1258 < 25*p^2)
    (hOne : 1258 < p^2 → Narrow (p^2)) : Narrow (25*p^2) := by
  by_cases h : 1258 < p^2
  · exact scaleFive (hOne h)
  · have lo : 9 ≤ p := by
      apply Classical.byContradiction
      intro hs
      have hp8 : p ≤ 7 := by omega
      have sq7 := Nat.mul_le_mul hp8 hp8
      simp [Nat.pow_two] at hsize
      omega
    have hi : p ≤ 35 := by
      apply Classical.byContradiction
      intro hs
      have hp : 36 ≤ p := by omega
      have sq := Nat.mul_le_mul hp hp
      simp [Nat.pow_two] at h
      omega
    exact smallOdd lo hi ho

#print axioms twentyFive_from_one
end A395008TwentyFive
