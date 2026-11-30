import Lean
import A395008Moment

namespace A395008HeckeBound
open A395008Moment A395008TwentyFive

/-- Integer-scaled components: 55 P₄ and 1155 P₆. -/
def norm (v : Triple) := v.1^2+v.2.1^2+v.2.2^2
def sym2 (v : Triple) := v.1^2*v.2.1^2+v.2.1^2*v.2.2^2+v.2.2^2*v.1^2
def h4 (v : Triple) : Int := 5*(sym2 v : Int)-(norm v : Int)^2
def h6 (v : Triple) : Int := 1155*(moment v : Int)-21*(norm v : Int)*h4 v-11*(norm v : Int)^3

theorem coefficient_at_cutoff {p a : Nat} (l : Nat) (hp : 1022 ≤ p)
    (deligne : a^2 ≤ 4*p^(2*l+1)) : 16*a ≤ (p+1)*p^l := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have base : 1024*p ≤ (p+1)^2 := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hp
    subst p; grind
  have mult := Nat.mul_le_mul_right ((p^l)^2) base
  have hpow : p^(2*l+1) = p*(p^l)^2 := by rw [Nat.pow_succ, Nat.mul_comm 2 l, Nat.pow_mul]; grind
  rw [hpow] at deligne
  have d := Nat.mul_le_mul_left 256 deligne
  grind

private theorem squares_sym {X Y Z : Nat} (h1 : Z ≤ Y) (h2 : Y ≤ X) :
    3*(X*Y+Y*Z+Z*X) ≤ (X+Y+Z)^2 ∧ 27*(X*Y*Z) ≤ (X+Y+Z)^3 := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h2
  subst X; subst Y; constructor <;> grind

private theorem absbounds (z : Int) : -(z.natAbs : Int) ≤ z ∧ z ≤ z.natAbs :=
  ⟨by have := @Int.le_natAbs (-z); simp at this; omega, Int.le_natAbs⟩

private theorem abs_of_bounds {z : Int} {k : Nat} (lo : -(k : Int) ≤ z) (hi : z ≤ k) :
    z.natAbs ≤ k := by cases z <;> simp_all <;> omega

theorem seedBudget (v : Triple) (hzy : v.2.2 ≤ v.2.1) (hyx : v.2.1 ≤ v.1) :
    12*(21*norm v*(h4 v).natAbs + (h6 v).natAbs) ≤ 1155*(norm v)^3 := by
  have b := squares_sym (Nat.pow_le_pow_left hzy 2) (Nat.pow_le_pow_left hyx 2)
  have s : 3*sym2 v ≤ (norm v)^2 := b.1
  have hp : (v.1*v.2.1*v.2.2)^2 = v.1^2*v.2.1^2*v.2.2^2 := by grind
  have f : 27*moment v ≤ (norm v)^3 := by unfold moment; rw [hp]; exact b.2
  have hi4 : h4 v ≤ ((norm v)^2 : Nat) := by
    simp only [h4, ← Int.natCast_pow]; omega
  have lo4 : -(((norm v)^2 : Nat) : Int) ≤ h4 v := by
    simp only [h4, ← Int.natCast_pow]; omega
  have a4 := abs_of_bounds lo4 hi4
  have ma := Nat.mul_le_mul_left (norm v) a4
  have c3 : norm v * norm v^2 = norm v^3 := by grind
  rw [c3] at ma
  have sh : (h6 v).natAbs ≤ 1155*moment v+21*norm v*(h4 v).natAbs+11*norm v^3 := by
    unfold h6
    have g := Int.natAbs_sub_le (1155*(moment v : Int)-21*(norm v : Int)*h4 v) (11*(norm v : Int)^3)
    have k := Int.natAbs_sub_le (1155*(moment v : Int)) (21*(norm v : Int)*h4 v)
    simp [Int.natAbs_mul, Int.natAbs_pow] at g k
    omega
  simp only [Nat.mul_assoc] at sh ⊢
  omega

private theorem trace_sum {shell : List Triple} {n : Nat} (g : ∀ v ∈ shell, norm v=n) :
    (shell.map h6).sum + 21*(n : Int)*(shell.map h4).sum + 11*(shell.length*n^3 : Nat) =
    1155*((shell.map moment).sum : Int) := by
  induction shell with
  | nil => simp
  | cons v vs ih =>
    have hv := g v (by simp)
    have hh := ih (by intro w hw; exact g w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
      Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
    simp only [h6, hv] at *
    grind

/-- A uniform attenuation of both shell harmonics by 1/16 suffices.
The multiplicity and the seed norm are explicit. -/
theorem narrow_of_attenuation {p : Nat} (hp : 0 < p) (v : Triple)
    (hm : 0 < norm v) (hzy : v.2.2 ≤ v.2.1) (hyx : v.2.1 ≤ v.1)
    (shell : List Triple) (hc : 0 < shell.length)
    (hg : ∀ w ∈ shell, w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1 ∧ norm w=norm v*p^2)
    (small4 : 16*((shell.map h4).sum).natAbs ≤ shell.length*p^4*(h4 v).natAbs)
    (small6 : 16*((shell.map h6).sum).natAbs ≤ shell.length*p^6*(h6 v).natAbs) :
    Narrow (norm v*p^2) := by
  let n := norm v*p^2
  let k := shell.length
  have geom : ∀ w ∈ shell, norm w=n := by intro w hw; exact (hg w hw).2.2
  have mass := trace_sum geom
  have seeds := Nat.mul_le_mul_left (k*p^6) (seedBudget v hzy hyx)
  have e4 : 16*(21*n*((shell.map h4).sum).natAbs) ≤ k*p^6*(21*norm v*(h4 v).natAbs) := by
    have h := Nat.mul_le_mul_left (21*n) small4
    dsimp [k,n] at *; grind
  have e6 : 16*((shell.map h6).sum).natAbs ≤ k*p^6*(h6 v).natAbs := small6
  have e := Nat.add_le_add e4 e6
  have e' : 192*(21*n*((shell.map h4).sum).natAbs + ((shell.map h6).sum).natAbs) ≤ 1155*(k*n^3) := by
    have hh := Nat.mul_le_mul_left 12 e
    dsimp [n] at *; grind
  let diff := 1155*((shell.map moment).sum : Int) - 11*(k*n^3 : Nat)
  have de : diff = 21*(n : Int)*(shell.map h4).sum + (shell.map h6).sum := by dsimp [diff,k]; grind
  have absd : diff.natAbs ≤ 21*n*((shell.map h4).sum).natAbs + ((shell.map h6).sum).natAbs := by
    rw [de]; have h := Int.natAbs_add_le (21*(n : Int)*(shell.map h4).sum) (shell.map h6).sum
    simpa [Int.natAbs_mul] using h
  have hdn := (absbounds diff).1
  dsimp [diff] at hdn
  apply narrow_of_spectral_error (shell := shell) (by omega) (Nat.mul_pos hm (Nat.pow_pos (by omega) (n := 2)))
    (by intro w hw; obtain ⟨a,b,c⟩ := hg w hw; exact ⟨a,b,c.symm⟩)
  change 192*(k*n^3) ≤ 192*105*(shell.map moment).sum +105*(k*n^3)
  omega

/-- From the two normalized newform coefficient bounds and the two raw
Hurwitz-shell identities, with the 24-unit factor included, to a narrow triple. -/
theorem narrow_of_coefficients {p : Nat} (hp : 1022 ≤ p) (v : Triple)
    (hm : 0 < norm v) (hzy : v.2.2 ≤ v.2.1) (hyx : v.2.1 ≤ v.1)
    (shell : List Triple) (hc : shell.length = 24*(p+1))
    (hg : ∀ w ∈ shell, w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1 ∧ norm w=norm v*p^2)
    (a4 a6 : Int)
    (t4 : (shell.map h4).sum = 24*a4*h4 v) (t6 : (shell.map h6).sum = 24*a6*h6 v)
    (d4 : a4.natAbs^2 ≤ 4*p^9) (d6 : a6.natAbs^2 ≤ 4*p^13) :
    Narrow (norm v*p^2) := by
  have s4 : ((shell.map h4).sum).natAbs = 24*a4.natAbs*(h4 v).natAbs := by
    rw [t4]; simp [Int.natAbs_mul]
  have s6 : ((shell.map h6).sum).natAbs = 24*a6.natAbs*(h6 v).natAbs := by
    rw [t6]; simp [Int.natAbs_mul]
  have b4 := coefficient_at_cutoff 4 hp d4
  have b6 := coefficient_at_cutoff 6 hp d6
  apply narrow_of_attenuation (by omega) v hm hzy hyx shell (by omega) hg
  · rw [s4,hc]
    have t := Nat.mul_le_mul_right (24*(h4 v).natAbs) b4
    grind
  · rw [s6,hc]
    have t := Nat.mul_le_mul_right (24*(h6 v).natAbs) b6
    grind

#print axioms narrow_of_coefficients
end A395008HeckeBound
