import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Sqrt

namespace A395008SquarefreeZero

def VenueWidth (n : ℕ) : Prop :=
  ∃ x y z : ℕ, z≤y ∧ y≤x ∧ n=x^2+y^2+z^2 ∧ 148*(x-z)^2≤81*n

def BinaryNorm (d : ℕ) : Prop := ∃ a b : ℕ, d=a^2+a*b+b^2

private theorem reconstruct {n s a b : ℕ}
    (h : s^2+2*(a^2+a*b+b^2)=3*n) (hw : 645*n≤296*s^2)
    (hmod : 3 ∣ (s:ℤ)-a-2*b) : VenueWidth n := by
  obtain ⟨r,hr⟩ := hmod
  have hh : (s:ℤ)^2+2*((a:ℤ)^2+a*b+(b:ℤ)^2)=3*n := by exact_mod_cast h
  have hbound : 645*(n:ℤ)≤296*(s:ℤ)^2 := by exact_mod_cast hw
  have hs : (a:ℤ)+2*b≤s := by
    by_contra! hn
    have hs' : 0 < (a:ℤ)+2*b+s := by omega
    nlinarith [mul_pos (show 0<(a:ℤ)+2*b-s by omega) hs', sq_nonneg (a:ℤ),
      sq_nonneg (s:ℤ), sq_nonneg (b:ℤ)]
  have hr0 : 0 ≤ r := by omega
  let z := r.toNat
  have ht : (z:ℤ)=r := by dsimp [z]; omega
  refine ⟨z+b+a,z+b,z,by omega,by omega,?_,?_⟩
  · have heq : (s:ℤ)=3*r+a+2*b := by omega
    rw [heq] at hh
    have he : (n:ℤ)=((z:ℤ)+b+a)^2+((z:ℤ)+b)^2+(z:ℤ)^2 := by rw [ht]; nlinarith [hh]
    exact_mod_cast he
  · have ht' : z+b+a-z = a+b := by omega
    rw [ht']
    have he : 148*((a:ℤ)+b)^2 ≤ 81*n := by
      nlinarith [sq_nonneg ((a:ℤ)-b)]
    exact_mod_cast he

/-- A binary norm in a short interval suffices. The coordinate sum s and one
of the two orientations of (a,b) reconstruct an ordered nonnegative triple. -/
theorem norm_window {n s d : ℕ} (h : s^2+2*d=3*n) (hw : 645*n≤296*s^2)
    (hnorm : BinaryNorm d) : VenueWidth n := by
  obtain ⟨a,b,rfl⟩ := hnorm
  have eqn : (s:ℤ)^2+2*((a:ℤ)^2+a*b+(b:ℤ)^2)=3*n := by exact_mod_cast h
  have hr : (((s:ℤ)%3)*((s:ℤ)%3)+2*(((a:ℤ)%3)*((a:ℤ)%3)+((a:ℤ)%3)*((b:ℤ)%3)+((b:ℤ)%3)*((b:ℤ)%3)))%3=0 := by
    have he := congrArg (fun v : ℤ => v%3) eqn
    simpa [sq,Int.add_emod,Int.mul_emod] using he
  have hmod : 3 ∣ (s:ℤ)-a-2*b ∨ 3 ∣ (s:ℤ)-b-2*a := by
    have a3 : (a:ℤ)%3=0 ∨ (a:ℤ)%3=1 ∨ (a:ℤ)%3=2 := by omega
    have b3 : (b:ℤ)%3=0 ∨ (b:ℤ)%3=1 ∨ (b:ℤ)%3=2 := by omega
    have s3 : (s:ℤ)%3=0 ∨ (s:ℤ)%3=1 ∨ (s:ℤ)%3=2 := by omega
    rcases a3 with ha|ha|ha <;> rcases b3 with hb|hb|hb <;> rcases s3 with hs|hs|hs <;>
      simp only [ha,hb,hs] at hr <;> omega
  rcases hmod with hgood|hgood
  · exact reconstruct h hw hgood
  · exact reconstruct (a:=b) (b:=a) (by nlinarith [h]) hw hgood

/-- Exact (with width checked explicitly) coordinate-sum certificate in the
opposite direction, useful for distinguishing a sufficient bound from a necessity. -/
theorem norm_of_triple {n x y z : ℕ} (hzy : z≤y) (hyx : y≤x)
    (hn : n=x^2+y^2+z^2) :
    (x+y+z)^2+2*((x-y)^2+(x-y)*(y-z)+(y-z)^2)=3*n := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hyx
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hzy
  subst x
  subst y
  simp at *
  nlinarith


private theorem norm_of_int {n : ℕ} {u v : ℤ} (h : (n:ℤ)=u^2+u*v+v^2) : BinaryNorm n := by
  have mk (a b : ℤ) (ha : 0≤a) (hb : 0≤b) (he : a^2+a*b+b^2=u^2+u*v+v^2) : BinaryNorm n := by
    refine ⟨a.toNat,b.toNat,?_⟩
    have h' : (n:ℤ)=(a.toNat:ℤ)^2+(a.toNat:ℤ)*(b.toNat:ℤ)+(b.toNat:ℤ)^2 := by
      rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb, he, h]
    exact_mod_cast h'
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv <;>
    rcases le_total 0 (u+v) with hs|hs
  all_goals first
    | exact mk u v (by omega) (by omega) (by ring)
    | exact mk (-u) (-v) (by omega) (by omega) (by ring)
    | exact mk (u+v) (-v) (by omega) (by omega) (by ring)
    | exact mk (-(u+v)) u (by omega) (by omega) (by ring)
    | exact mk (u+v) (-u) (by omega) (by omega) (by ring)
    | exact mk (-(u+v)) v (by omega) (by omega) (by ring)

private theorem norm_mod_four (a b : ℤ) : (a^2+a*b+b^2)%4 ≠ 2 := by
  have ha : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  have hb : b%4=0 ∨ b%4=1 ∨ b%4=2 ∨ b%4=3 := by omega
  rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;> norm_num [sq,Int.add_emod,Int.mul_emod,ha,hb]

/-- A root of the third cyclotomic polynomial modulo an odd integer gives
an Eisenstein norm. This argument does not assume primality. -/
theorem norm_of_cubic_root {m : ℕ} (ho : Odd m) (r : ZMod m) (hr : r^2+r+1=0) : BinaryNorm m := by
  obtain ⟨k,hk⟩ := ho
  have hm : 0<m := by omega
  let : NeZero m := ⟨by omega⟩
  let L := m.sqrt
  by_cases he : L^2=m
  · exact ⟨L,0,by simpa using he.symm⟩
  have hL : (L:ℤ)^2 < m := by
    have hle : L*L ≤ m := Nat.sqrt_le m
    have hn : L^2 < m := by rw [← sq] at hle; omega
    exact_mod_cast hn
  let F := Fin (L+1) × Fin (L+1)
  let f : F → ZMod m := fun w => (w.1.val:ZMod m)-r*w.2.val
  have hcard : Fintype.card (ZMod m) < Fintype.card F := by
    simpa [F,L] using Nat.lt_succ_sqrt m
  obtain ⟨v,w,hd,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let a : ℤ := (v.1.val:ℤ)-w.1.val
  let b : ℤ := (v.2.val:ℤ)-w.2.val
  have hne : a≠0 ∨ b≠0 := by
    by_contra! h
    apply hd
    exact Prod.ext (Fin.ext (by dsimp [a] at h; omega)) (Fin.ext (by dsimp [b] at h; omega))
  have ha : -(L:ℤ) ≤ a ∧ a ≤ L := by
    dsimp [a]; have hv:=v.1.isLt; have hw:=w.1.isLt; omega
  have hb : -(L:ℤ) ≤ b ∧ b ≤ L := by
    dsimp [b]; have hv:=v.2.isLt; have hw:=w.2.isLt; omega
  have hrel : (a:ZMod m)=r*(b:ZMod m) := by
    dsimp [f] at hf
    dsimp [a,b]
    push_cast
    rw [mul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp hf
  have hdiv : (m:ℤ) ∣ a^2+a*b+b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hrel,show (r*(b:ZMod m))^2+r*b*b+b^2=(r^2+r+1)*b^2 by ring,hr,zero_mul]
  have hp : 0<a^2+a*b+b^2 := by
    rcases hne with h|h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (a+2*b)]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (2*a+b)]
  have hu : a^2+a*b+b^2<3*m := by
    nlinarith [mul_nonneg (show 0≤(L:ℤ)-a by omega) (show 0≤(L:ℤ)+a by omega),
      mul_nonneg (show 0≤(L:ℤ)-b by omega) (show 0≤(L:ℤ)+b by omega),sq_nonneg (a-b)]
  obtain ⟨c,hc⟩ := hdiv
  have hc1 : 1 ≤ c := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ (m:ℤ) by omega) (show 0≤ -c by omega)]
  have hc2 : c≤2 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ (m:ℤ) by omega) (show 0≤c-3 by omega)]
  have hnot := norm_mod_four a b
  have hc3 : c=1 := by
    by_contra! h
    have htwo : c=2 := by omega
    rw [htwo] at hc
    omega
  exact norm_of_int (by simpa [hc3] using hc.symm)

/-- Purely arithmetic sufficient condition for the venue's geometric conclusion. -/
theorem arithmetic_window {n s c m : ℕ} (h : s^2+2*(c^2*m)=3*n)
    (hw : 645*n≤296*s^2) (ho : Odd m) (r : ZMod m) (hr : r^2+r+1=0) : VenueWidth n := by
  obtain ⟨a,b,hab⟩ := norm_of_cubic_root ho r hr
  apply norm_window h hw
  exact ⟨c*a,c*b,by rw [hab]; ring⟩

/-- The remaining arithmetic obligation for squarefree radii divisible by 3. -/
def ZeroWindow : Prop :=
  ∀ n : ℕ, 1258<n → Squarefree n → n%8≠7 → n%3=0 →
    ∃ s c m : ℕ, s^2+2*(c^2*m)=3*n ∧ 645*n≤296*s^2 ∧ Odd m ∧
      ∃ r : ZMod m, r^2+r+1=0

theorem exact_zero_mod_three_of_window (H : ZeroWindow) :
    ∀ n : ℕ, 1258<n → Squarefree n → n%8≠7 → n%3=0 →
      ∃ x y z : ℕ, z≤y ∧ y≤x ∧ n=x^2+y^2+z^2 ∧ 148*(x-z)^2≤81*n := by
  intro n hn hs h8 h3
  obtain ⟨s,c,m,h,hw,ho,r,hr⟩ := H n hn hs h8 h3
  exact arithmetic_window h hw ho r hr

end A395008SquarefreeZero
