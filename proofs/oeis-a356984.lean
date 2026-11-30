import OMAStatements.S_oeis_a356984
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Prod

/-!
A356984, conjectured by Scott R. Shannon and formulated in PR #100687 by
@alireza-karimi. The crossing lemmas adapt the merged A357007 vertex proof
credited to @marcusbuffett. The region count uses the affine chord insertion
and sign-pattern argument contributed by Team 5.
-/

/-! The affine and determinant lemmas below are adapted from the merged
proofs/oeis-a357007.lean, credited to @marcusbuffett, blob
d1b9eb9394f52798a436dc51b5ea0e605f8ff582. -/

namespace Team4.Crossings
open OMA.S_oeis_a356984

noncomputable def L (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2 / 2, p.2 * (Real.sqrt 3 / 2))

theorem L_inj : Function.Injective L := by
  intro p q h
  simp only [L, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have e2 : p.2 = q.2 := by
    have : (p.2 - q.2) * (Real.sqrt 3 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  exact Prod.ext (by linarith) e2

theorem L_affine (a b : ℝ × ℝ) (θ : ℝ) : L (a + θ • (b - a)) = L a + θ • (L b - L a) := by
  refine Prod.ext ?_ ?_ <;> simp [L] <;> ring

theorem seg_L (a b : ℝ × ℝ) : segment ℝ (L a) (L b) = L '' segment ℝ a b := by
  rw [segment_eq_image', segment_eq_image', Set.image_image]
  congr 1
  funext θ
  exact (L_affine a b θ).symm


noncomputable def P (i : Fin 3) (t : ℝ) : ℝ × ℝ :=
  if i = 0 then (t, 0) else if i = 1 then (1 - t, t) else (0, 1 - t)

/-- Cross product `(b - a) × (p - a)`. -/
def F (a b p : ℝ × ℝ) : ℝ := (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

theorem e11 (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
theorem e12 (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> decide
theorem e21 (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> decide
theorem e22 (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> decide

theorem rel3 (i i' : Fin 3) : i' = i ∨ i' = i + 1 ∨ i' = i + 2 := by
  fin_cases i <;> fin_cases i' <;> decide

theorem ne_succ (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide
theorem succ_ne (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
theorem succ_succ_ne (i : Fin 3) : i + 1 + 1 ≠ i := by fin_cases i <;> decide

theorem FA (i : Fin 3) (s t : ℝ) : F (P i s) (P (i + 1) s) (P i t) = s * (s - t) := by
  fin_cases i <;> simp [F, P] <;> ring

theorem FB (i : Fin 3) (s t : ℝ) :
    F (P i s) (P (i + 1) s) (P (i + 1) t) = (s - 1) * (s - t) := by
  fin_cases i <;> simp [F, P] <;> ring

theorem FC (i : Fin 3) (s t : ℝ) :
    F (P i s) (P (i + 1) s) (P (i + 2) t) = s ^ 2 + 2 * s * t - 2 * s - t + 1 := by
  fin_cases i <;> simp [F, P] <;> ring

theorem g_pos {s t : ℝ} (_hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1) :
    0 < s ^ 2 + 2 * s * t - 2 * s - t + 1 := by
  nlinarith [sq_nonneg (1 - s - t), mul_pos ht (sub_pos.2 ht1)]


theorem mem_seg {a b p : ℝ × ℝ} :
    p ∈ segment ℝ a b ↔ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ p = a + θ • (b - a) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    exact ⟨θ, h0, h1, rfl⟩
  · rintro ⟨θ, h0, h1, rfl⟩
    exact ⟨θ, ⟨h0, h1⟩, rfl⟩

theorem F_param (a b c d : ℝ × ℝ) (θ : ℝ) :
    F a b (c + θ • (d - c)) = (1 - θ) * F a b c + θ * F a b d := by
  simp only [F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

theorem F_zero_of_mem {a b p : ℝ × ℝ} (h : p ∈ segment ℝ a b) : F a b p = 0 := by
  obtain ⟨θ, -, -, rfl⟩ := mem_seg.1 h
  rw [F_param]
  simp only [F]
  ring

theorem not_mem_of_pos {a b c d p : ℝ × ℝ} (hc : 0 < F a b c) (hd : 0 < F a b d)
    (hp : p ∈ segment ℝ c d) : p ∉ segment ℝ a b := by
  intro hab
  obtain ⟨θ, h0, h1, rfl⟩ := mem_seg.1 hp
  have := F_zero_of_mem hab
  rw [F_param] at this
  rcases eq_or_lt_of_le h0 with h | h
  · subst h
    linarith
  · nlinarith [mul_pos h hd, mul_nonneg (sub_nonneg.2 h1) hc.le]

theorem eq_of_mem_zero {a b c d p : ℝ × ℝ} (hc : F a b c = 0) (hd : F a b d ≠ 0)
    (hp : p ∈ segment ℝ c d) (hpab : p ∈ segment ℝ a b) : p = c := by
  obtain ⟨θ, -, -, rfl⟩ := mem_seg.1 hp
  have := F_zero_of_mem hpab
  rw [F_param, hc] at this
  have hθ : θ = 0 := by
    rcases mul_eq_zero.1 (show θ * F a b d = 0 by linarith) with h | h
    · exact h
    · exact absurd h hd
  subst hθ
  simp

theorem uniq2 {a b c d x y : ℝ × ℝ} (hx1 : F a b x = 0) (hy1 : F a b y = 0)
    (hx2 : F c d x = 0) (hy2 : F c d y = 0) (hD : F a b d - F a b c ≠ 0) : x = y := by
  unfold F at hx1 hy1 hx2 hy2 hD
  have k1 : (b.1 - a.1) * (x.2 - y.2) - (b.2 - a.2) * (x.1 - y.1) = 0 := by
    linear_combination hx1 - hy1
  have k2 : (d.1 - c.1) * (x.2 - y.2) - (d.2 - c.2) * (x.1 - y.1) = 0 := by
    linear_combination hx2 - hy2
  have hD' : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0 := by
    intro h; apply hD; linear_combination h
  have w1 : x.1 - y.1 = 0 := by
    have : ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) * (x.1 - y.1) = 0 := by
      linear_combination (d.1 - c.1) * k1 - (b.1 - a.1) * k2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD'
    · exact h
  have w2 : x.2 - y.2 = 0 := by
    have : ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) * (x.2 - y.2) = 0 := by
      linear_combination (d.2 - c.2) * k1 - (b.2 - a.2) * k2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD'
    · exact h
  exact Prod.ext (by linarith) (by linarith)

theorem ratio_mem {ga gb : ℝ} (h : ga * gb < 0) :
    0 ≤ ga / (ga - gb) ∧ ga / (ga - gb) ≤ 1 ∧ ga / (ga - gb) * (ga - gb) = ga := by
  have hd : ga - gb ≠ 0 := by
    intro h'
    have : ga = gb := by linarith
    rw [this] at h
    nlinarith [sq_nonneg gb]
  set l := ga / (ga - gb) with hl
  have hm : l * (ga - gb) = ga := div_mul_cancel₀ ga hd
  have e : l * (ga - gb) ^ 2 = ga * (ga - gb) := by linear_combination (ga - gb) * hm
  refine ⟨?_, ?_, hm⟩
  · by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg (ga - gb), sq_nonneg ga,
      mul_nonneg (le_of_lt (neg_pos.2 hneg)) (sq_nonneg (ga - gb))]
  · by_contra hgt
    push Not at hgt
    have e2 : (l - 1) * (ga - gb) ^ 2 = gb * (ga - gb) := by linear_combination (ga - gb) * hm
    nlinarith [sq_nonneg (ga - gb), sq_nonneg gb,
      mul_nonneg (le_of_lt (sub_pos.2 hgt)) (sq_nonneg (ga - gb))]

/-- The crossing point of two segments. -/
noncomputable def xpt (a b c d : ℝ × ℝ) : ℝ × ℝ :=
  a + (F c d a / (F c d a - F c d b)) • (b - a)

theorem cross {a b c d : ℝ × ℝ} (h1 : F c d a * F c d b < 0) (h2 : F a b c * F a b d < 0) :
    xpt a b c d ∈ segment ℝ a b ∧ xpt a b c d ∈ segment ℝ c d ∧
      ∀ p, p ∈ segment ℝ a b → p ∈ segment ℝ c d → p = xpt a b c d := by
  obtain ⟨l0, l1, hl⟩ := ratio_mem h1
  obtain ⟨m0, m1, hm⟩ := ratio_mem h2
  have hx : xpt a b c d ∈ segment ℝ a b := mem_seg.2 ⟨_, l0, l1, rfl⟩
  have hxF : F c d (xpt a b c d) = 0 := by
    unfold xpt
    rw [F_param]
    linear_combination (-1 : ℝ) * hl
  set y := c + (F a b c / (F a b c - F a b d)) • (d - c) with hy
  have hyseg : y ∈ segment ℝ c d := mem_seg.2 ⟨_, m0, m1, rfl⟩
  have hyF : F a b y = 0 := by
    rw [hy, F_param]
    linear_combination (-1 : ℝ) * hm
  have hD : F a b d - F a b c ≠ 0 := by
    intro h
    have : F a b c = F a b d := by linarith
    rw [this] at h2
    nlinarith [sq_nonneg (F a b d)]
  have hxy : xpt a b c d = y :=
    uniq2 (F_zero_of_mem hx) hyF hxF (F_zero_of_mem hyseg) hD
  refine ⟨hx, by rw [hxy]; exact hyseg, fun p hp hq => ?_⟩
  obtain ⟨θ, -, -, rfl⟩ := mem_seg.1 hp
  have hz := F_zero_of_mem hq
  rw [F_param] at hz
  have hd : F c d a - F c d b ≠ 0 := by
    intro h
    have : F c d a = F c d b := by linarith
    rw [this] at h1
    nlinarith [sq_nonneg (F c d b)]
  have : θ = F c d a / (F c d a - F c d b) := by
    rw [eq_div_iff hd]
    linarith
  rw [this]
  rfl

/-! ## The configuration -/


theorem same_tri {i i' : Fin 3} (hi : i' = i + 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ (P i t) (P (i + 1) t))
    (hq : p ∈ segment ℝ (P i' t) (P (i' + 1) t)) : p = P i' t := by
  subst hi
  have h1 := FB i t t
  have h2 := FC i t t
  rw [← e11] at h2
  exact eq_of_mem_zero (by rw [h1]; ring) (by rw [h2]; nlinarith [sq_nonneg (t - 1 / 2)]) hq hp

theorem cross_same (i : Fin 3) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht1 : t < 1) :
    F (P i t) (P (i + 1) t) (P i s) * F (P i t) (P (i + 1) t) (P (i + 1) s) < 0 ∧
      F (P i s) (P (i + 1) s) (P i t) * F (P i s) (P (i + 1) s) (P (i + 1) t) < 0 := by
  rw [FA, FB, FA, FB]
  have hq : 0 < (t - s) ^ 2 := pow_pos (sub_pos.2 hst) 2
  constructor
  · have : t * (t - s) * ((t - 1) * (t - s)) = -(t * (1 - t) * (t - s) ^ 2) := by ring
    rw [this]
    exact neg_neg_of_pos (mul_pos (mul_pos (by linarith) (by linarith)) hq)
  · have : s * (s - t) * ((s - 1) * (s - t)) = -(s * (1 - s) * (t - s) ^ 2) := by ring
    rw [this]
    exact neg_neg_of_pos (mul_pos (mul_pos hs (by linarith)) hq)

theorem cross_adj {i i' : Fin 3} (hi : i' = i + 1) {s t : ℝ} (ht : 0 < t) (hts : t < s)
    (hs1 : s < 1) :
    F (P i' t) (P (i' + 1) t) (P i s) * F (P i' t) (P (i' + 1) t) (P (i + 1) s) < 0 ∧
      F (P i s) (P (i + 1) s) (P i' t) * F (P i s) (P (i + 1) s) (P (i' + 1) t) < 0 := by
  subst hi
  have h1 := FC (i + 1) t s
  rw [e12] at h1
  have h2 := FA (i + 1) t s
  have h3 := FB i s t
  have h4 := FC i s t
  rw [← e11] at h4
  rw [h1, h2, h3, h4]
  constructor
  · exact mul_neg_of_pos_of_neg (g_pos (by linarith) (by linarith) hs1)
      (mul_neg_of_pos_of_neg ht (by linarith))
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      (g_pos (by linarith) ht (by linarith))

theorem disj_adj {i i' : Fin 3} (hi : i' = i + 1) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht1 : t < 1) {p : ℝ × ℝ} (hp : p ∈ segment ℝ (P i s) (P (i + 1) s))
    (hq : p ∈ segment ℝ (P i' t) (P (i' + 1) t)) : False := by
  subst hi
  have h3 := FB i s t
  have h4 := FC i s t
  rw [← e11] at h4
  have c1 : 0 < F (P i s) (P (i + 1) s) (P (i + 1) t) := by rw [h3]; nlinarith
  have c2 : 0 < F (P i s) (P (i + 1) s) (P (i + 1 + 1) t) := by
    rw [h4]; exact g_pos (by linarith) (by linarith) ht1
  exact not_mem_of_pos c1 c2 hq hp


theorem vert_eq (n : ℕ) (k : Fin n) (i : Fin 3) :
    innerVert n k i = L (P i (((k.val+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ))) := by
  fin_cases i <;> apply Prod.ext <;>
    norm_num [innerVert, corner, L, P,
      show (0 : Fin 3)+1=1 by decide, show (1 : Fin 3)+1=2 by decide,
      show (2 : Fin 3)+1=0 by decide,
      show (⟨2, by decide⟩ : Fin 3)+1=0 by decide] <;> ring

private theorem transport (a b c d : ℝ × ℝ)
    (h : ∃! p, p ∈ segment ℝ a b ∧ p ∈ segment ℝ c d) :
    ∃! p, p ∈ segment ℝ (L a) (L b) ∧ p ∈ segment ℝ (L c) (L d) := by
  obtain ⟨p, hp, hu⟩ := h
  rw [seg_L, seg_L]
  refine ⟨L p, ⟨⟨p, hp.1, rfl⟩, ⟨p, hp.2, rfl⟩⟩, ?_⟩
  rintro q ⟨⟨r, hr, rfl⟩, ⟨s, hs, he⟩⟩
  have hsr := L_inj he
  subst s
  rw [hu r ⟨hr, hs⟩]

/-- For each edge i of the earlier triangle j, its intersections with the
later triangle k are singleton sets on edges i and i+2 and empty on edge i+1. -/
theorem exactPairIntersections (n : ℕ) (j k : Fin n) (hjk : j < k) (i : Fin 3) :
    (∃! p, p ∈ innerEdge n j i ∧ p ∈ innerEdge n k i) ∧
    (∃! p, p ∈ innerEdge n j i ∧ p ∈ innerEdge n k (i+2)) ∧
    (∀ p, p ∈ innerEdge n j i → p ∈ innerEdge n k (i+1) → False) := by
  let s : ℝ := ((j.val+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)
  let t : ℝ := ((k.val+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)
  have hd : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hs : 0 < s := div_pos (by positivity) hd
  have hst : s < t := by
    apply div_lt_div_of_pos_right _ hd
    exact_mod_cast (show j.val+1 < k.val+1 from by omega)
  have ht : t < 1 := by
    apply (div_lt_one hd).2
    exact_mod_cast (show k.val+1 < n+1 from by omega)
  simp only [innerEdge, vert_eq]
  change _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · apply transport
    obtain ⟨ha, hb, hu⟩ := cross (cross_same i hs hst ht).1 (cross_same i hs hst ht).2
    exact ⟨_, ⟨ha, hb⟩, fun q hq => hu q hq.1 hq.2⟩
  · apply transport
    have hc := cross_adj (i := i+2) (i' := i) (e21 i).symm hs hst ht
    obtain ⟨ha, hb, hu⟩ := cross hc.2 hc.1
    exact ⟨_, ⟨ha, hb⟩, fun q hq => hu q hq.1 hq.2⟩
  · rw [seg_L, seg_L]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have hqp := L_inj he
    subst q
    exact disj_adj rfl hs hst ht hp hq

end Team4.Crossings

namespace Team4

variable {ι E : Type*}
variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable [ContinuousAdd E] [ContinuousSMul ℝ E]

def signCell (U : Set E) (f : ι → E → ℝ) (x : E) : Set E :=
  {y | y ∈ U ∧ ∀ i, (0 < f i x ∧ 0 < f i y) ∨ (f i x < 0 ∧ f i y < 0)}

theorem component_eq_signCell (U : Set E) (f : ι → E → ℝ) (x : E)
    (hx : x ∈ U) (hn : ∀ y ∈ U, ∀ i, f i y ≠ 0)
    (hc : ∀ i, Continuous (f i)) (hv : Convex ℝ (signCell U f x)) :
    connectedComponentIn U x = signCell U f x := by
  have hxx : x ∈ signCell U f x := by
    refine ⟨hx, fun i => ?_⟩
    rcases lt_or_gt_of_ne (hn x hx i) with h | h
    · exact Or.inr ⟨h, h⟩
    · exact Or.inl ⟨h, h⟩
  apply Set.Subset.antisymm
  · intro y hy
    have hsub := connectedComponentIn_subset U x
    refine ⟨hsub hy, fun i => ?_⟩
    let up : Set E := {z | 0 < f i z}
    let down : Set E := {z | f i z < 0}
    have ou : IsOpen up := isOpen_lt continuous_const (hc i)
    have od : IsOpen down := isOpen_lt (hc i) continuous_const
    have disj : Disjoint up down := by
      rw [Set.disjoint_left]
      exact fun _ hu hd => lt_asymm (show 0 < f i _ from hu) hd
    have cover : connectedComponentIn U x ⊆ up ∪ down := by
      intro z hz
      rcases lt_or_gt_of_ne (hn z (hsub hz) i) with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hxc := mem_connectedComponentIn hx
    rcases isPreconnected_connectedComponentIn.subset_or_subset ou od disj cover with hh | hh
    · exact Or.inl ⟨hh hxc, hh hy⟩
    · exact Or.inr ⟨hh hxc, hh hy⟩
  · exact hv.isPreconnected.subset_connectedComponentIn hxx (fun _ h => h.1)

end Team4

namespace Team4.Canonical
open OMA.S_oeis_a356984 Team4.Crossings

private theorem L_surj : Function.Surjective L := by
  rintro ⟨a,b⟩
  have h : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨(a - b / Real.sqrt 3, 2*b / Real.sqrt 3), ?_⟩
  apply Prod.ext <;> simp only [L] <;> field_simp <;> ring

private theorem F_L (a b p : ℝ × ℝ) :
    F (L a) (L b) (L p) = (Real.sqrt 3 / 2) * F a b p := by
  simp only [L, F]
  ring

private theorem inside_L (p : ℝ × ℝ) :
    L p ∈ openTri ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < 1 := by
  have h : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  change (0 < p.2*(Real.sqrt 3/2) ∧
    p.2*(Real.sqrt 3/2) < Real.sqrt 3*(p.1+p.2/2) ∧
    p.2*(Real.sqrt 3/2) < Real.sqrt 3*(1-(p.1+p.2/2))) ↔ _
  rw [mul_pos_iff_of_pos_right (by positivity : 0 < Real.sqrt 3 / 2)]
  have eq : p.2*(Real.sqrt 3/2) = Real.sqrt 3*(p.2/2) := by ring
  rw [eq, mul_lt_mul_iff_right₀ h, mul_lt_mul_iff_right₀ h]
  constructor
  · rintro ⟨hy, hx, hs⟩
    exact ⟨by linarith, hy, by linarith⟩
  · rintro ⟨hx, hy, hs⟩
    exact ⟨hy, by linarith, by linarith⟩

private theorem zero_mem_chord (i : Fin 3) (t x y : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hx : 0 < x) (hy : 0 < y) (hs : x+y < 1)
    (hf : F (P i t) (P (i+1) t) (x,y) = 0) :
    (x,y) ∈ segment ℝ (P i t) (P (i+1) t) := by
  have h0 : (0 : Fin 3)+1=1 := by decide
  have h1 : (1 : Fin 3)+1=2 := by decide
  have h2 : (⟨2, by decide⟩ : Fin 3)+1=0 := by decide
  fin_cases i
  · simp [P, F, h0] at hf
    let u := y/t
    have hu0 : 0 < u := div_pos hy ht
    have huY : t*u = y := by dsimp [u]; field_simp
    have he : t*(x-(t+(1-2*t)*u)) = 0 := by
      linear_combination -hf - (1-2*t)*huY
    have huX : x = t+(1-2*t)*u := by
      have := (mul_eq_zero.mp he).resolve_left ht.ne'
      linarith
    have hu1 : u ≤ 1 := by
      by_contra! h
      have hg := mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ u-1 by linarith)
      nlinarith only [hg, hs, huX, huY]
    refine mem_seg.2 ⟨u, hu0.le, hu1, ?_⟩
    apply Prod.ext <;> simp [P, h0] <;> nlinarith only [huX, huY]
  · simp [P, F, h1] at hf
    let u := x/(1-t)
    have ht1 : 0 < 1-t := sub_pos.mpr ht'
    have hu0 : 0 < u := div_pos hx ht1
    have huX : (1-t)*u=x := by dsimp [u]; field_simp
    have he : (1-t)*(y-(1-t)-(2*t-1)*u)=0 := by
      linear_combination -hf - (2*t-1)*huX
    have huY : y = 1-t+(2*t-1)*u := by
      have := (mul_eq_zero.mp he).resolve_left ht1.ne'
      linarith
    have hu1 : u ≤ 1 := by
      by_contra! h
      have hg := mul_nonneg ht.le (show 0 ≤ u-1 by linarith)
      nlinarith only [hg, hs, huX, huY]
    refine mem_seg.2 ⟨1-u, sub_nonneg.mpr hu1, by linarith, ?_⟩
    apply Prod.ext <;> simp [P, h1] <;> nlinarith only [huX, huY]
  · simp [P, F, h2] at hf
    let u := x/t
    have hu0 : 0 < u := div_pos hx ht
    have huX : t*u=x := by dsimp [u]; field_simp
    have he : t*(y-(1-t)*(1-u))=0 := by
      linear_combination hf + (1-t)*huX
    have huY : y = (1-t)*(1-u) := by
      have := (mul_eq_zero.mp he).resolve_left ht.ne'
      linarith
    have hu1 : u ≤ 1 := by
      by_contra! h
      have hg := mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ u-1 by linarith)
      nlinarith only [hg, hy, huY]
    refine mem_seg.2 ⟨u, hu0.le, hu1, ?_⟩
    apply Prod.ext <;> simp [P, h2] <;> nlinarith only [huX, huY]

noncomputable def side (n : ℕ) (e : Fin n × Fin 3) (p : ℝ × ℝ) : ℝ :=
  F (innerVert n e.1 e.2) (innerVert n e.1 (e.2+1)) p

theorem side_continuous (n : ℕ) (e : Fin n × Fin 3) : Continuous (side n e) := by
  unfold side F
  fun_prop

theorem side_affine (n : ℕ) (e : Fin n × Fin 3) (a b : ℝ × ℝ) (r : ℝ) :
    side n e (a+r • (b-a)) = (1-r)*side n e a+r*side n e b :=
  F_param _ _ _ _ _

theorem mem_edge_iff_side_zero (n : ℕ) (e : Fin n × Fin 3) (p : ℝ × ℝ)
    (hp : p ∈ openTri) : (p ∈ innerEdge n e.1 e.2) ↔ side n e p = 0 := by
  obtain ⟨q, rfl⟩ := L_surj p
  obtain ⟨hx, hy, hs⟩ := (inside_L q).mp hp
  let t : ℝ := ((e.1.val+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)
  have hd : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have ht : 0 < t := div_pos (by positivity) hd
  have ht' : t < 1 := by
    apply (div_lt_one hd).2
    exact_mod_cast (show e.1.val+1 < n+1 from by omega)
  constructor
  · exact F_zero_of_mem
  · intro hz
    simp only [side, vert_eq, F_L] at hz
    have hS : Real.sqrt 3 / 2 ≠ 0 := ne_of_gt (by positivity)
    have hq := (mul_eq_zero.mp hz).resolve_left hS
    simp only [innerEdge, vert_eq, seg_L]
    exact ⟨q, zero_mem_chord e.2 t q.1 q.2 ht ht' hx hy hs hq, rfl⟩

theorem complement_eq_signDomain (n : ℕ) :
    complement n = {p | p ∈ openTri ∧ ∀ e, side n e p ≠ 0} := by
  ext p
  simp only [complement, Set.mem_sdiff, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq]
  exact and_congr_right fun h => forall_congr' fun e => not_congr (mem_edge_iff_side_zero n e p h)

private theorem weighted_pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
  rcases ha.eq_or_lt with hz | hp
  · have hb' : b = 1 := by linarith
    simpa [← hz, hb'] using hv
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hu) (mul_nonneg hb hv.le)

theorem openTri_open : IsOpen openTri := by
  change IsOpen ({p : ℝ × ℝ | 0 < p.2} ∩
    ({p : ℝ × ℝ | p.2 < Real.sqrt 3 * p.1} ∩
      {p : ℝ × ℝ | p.2 < Real.sqrt 3 * (1-p.1)}))
  exact (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd (by fun_prop)).inter
      (isOpen_lt continuous_snd (by fun_prop)))

theorem openTri_convex : Convex ℝ openTri := by
  apply convex_iff_add_mem.mpr
  intro x hx y hy a b ha hb hab
  change 0 < x.2 ∧ x.2 < Real.sqrt 3*x.1 ∧ x.2 < Real.sqrt 3*(1-x.1) at hx
  change 0 < y.2 ∧ y.2 < Real.sqrt 3*y.1 ∧ y.2 < Real.sqrt 3*(1-y.1) at hy
  refine ⟨weighted_pos _ _ _ _ ha hb hab hx.1 hy.1, ?_, ?_⟩
  · have h := weighted_pos a b _ _ ha hb hab (sub_pos.mpr hx.2.1) (sub_pos.mpr hy.2.1)
    change a*x.2+b*y.2 < Real.sqrt 3*(a*x.1+b*y.1)
    nlinarith only [h]
  · have h := weighted_pos a b _ _ ha hb hab (sub_pos.mpr hx.2.2) (sub_pos.mpr hy.2.2)
    change a*x.2+b*y.2 < Real.sqrt 3*(1-(a*x.1+b*y.1))
    have hr := congrArg (Real.sqrt 3 * ·) hab
    nlinarith only [h, hr]

theorem side_weighted (n : ℕ) (e : Fin n × Fin 3) (x y : ℝ × ℝ)
    (a b : ℝ) (hab : a+b=1) :
    side n e (a • x+b • y) = a*side n e x+b*side n e y := by
  have ha : 1-b = a := by linarith
  have hv : x+b • (y-x) = a • x+b • y := by
    apply Prod.ext <;> simp <;> rw [← ha] <;> ring
  rw [← hv, side_affine, ha]

theorem canonicalSignCell_convex (n : ℕ) (p : ℝ × ℝ) :
    Convex ℝ (Team4.signCell (complement n) (side n) p) := by
  apply convex_iff_add_mem.mpr
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx, hxs⟩
  rcases hy with ⟨hy, hys⟩
  rw [complement_eq_signDomain] at hx hy
  have hi := convex_iff_add_mem.mp openTri_convex hx.1 hy.1 ha hb hab
  have hs (e : Fin n × Fin 3) :
      (0 < side n e p ∧ 0 < side n e (a • x+b • y)) ∨
      (side n e p < 0 ∧ side n e (a • x+b • y) < 0) := by
    rw [side_weighted n e x y a b hab]
    rcases hxs e with ⟨hp, hxp⟩ | ⟨hp, hxp⟩
    · rcases hys e with ⟨_, hyp⟩ | ⟨hq, _⟩
      · exact Or.inl ⟨hp, weighted_pos _ _ _ _ ha hb hab hxp hyp⟩
      · exact (lt_asymm hp hq).elim
    · rcases hys e with ⟨hq, _⟩ | ⟨_, hyp⟩
      · exact (lt_asymm hq hp).elim
      · have h := weighted_pos a b _ _ ha hb hab (neg_pos.mpr hxp) (neg_pos.mpr hyp)
        exact Or.inr ⟨hp, by linarith⟩
  refine ⟨?_, hs⟩
  rw [complement_eq_signDomain]
  exact ⟨hi, fun e => (hs e).elim (fun h => ne_of_gt h.2) (fun h => ne_of_lt h.2)⟩

theorem canonicalComponent_eq_signCell (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ complement n) :
    connectedComponentIn (complement n) p = Team4.signCell (complement n) (side n) p :=
  Team4.component_eq_signCell _ _ _ hp
    (fun x hx => ((complement_eq_signDomain n ▸ hx).2))
    (side_continuous n) (canonicalSignCell_convex n p)

end Team4.Canonical


namespace Team4.Canonical
open OMA.S_oeis_a356984 Team4.Crossings

private theorem boundary_point (i : Fin 3) (t : ℝ) :
    L (P i t) ∉ openTri := by
  rw [inside_L]
  fin_cases i <;> simp [P]

private theorem strict_chord_point (i : Fin 3) (t r : ℝ)
    (ht : 0 < t) (ht' : t < 1) (hr : 0 < r) (hr' : r < 1) :
    L (P i t + r • (P (i+1) t - P i t)) ∈ openTri := by
  rw [inside_L]
  have h0 : (0 : Fin 3)+1=1 := by decide
  have h1 : (1 : Fin 3)+1=2 := by decide
  have h2 : (⟨2, by decide⟩ : Fin 3)+1=0 := by decide
  have hrt := mul_pos hr ht
  have hrt' := mul_pos hr (sub_pos.mpr ht')
  have hr't := mul_pos (sub_pos.mpr hr') ht
  have hr't' := mul_pos (sub_pos.mpr hr') (sub_pos.mpr ht')
  fin_cases i <;> simp [P, h0, h1, h2] <;>
    constructor <;> first | nlinarith only [hrt, hrt', hr't, hr't'] |
      (constructor <;> nlinarith only [hrt, hrt', hr't, hr't'])

theorem sameTriangle_no_common_interior (n : ℕ) (k : Fin n) (i j : Fin 3)
    (hij : i ≠ j) (p : ℝ × ℝ) (hp : p ∈ openTri)
    (hi : side n (k,i) p = 0) (hj : side n (k,j) p = 0) : False := by
  obtain ⟨q, rfl⟩ := L_surj p
  have hi' := (mem_edge_iff_side_zero n (k,i) (L q) hp).mpr hi
  have hj' := (mem_edge_iff_side_zero n (k,j) (L q) hp).mpr hj
  simp only [innerEdge, vert_eq, seg_L] at hi' hj'
  obtain ⟨qi, hqi, hq⟩ := hi'
  obtain ⟨qj, hqj, hq'⟩ := hj'
  have ei := L_inj hq
  have ej := L_inj hq'
  subst qi
  subst qj
  let t : ℝ := ((k.val+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)
  have hd : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have ht : 0 < t := div_pos (by positivity) hd
  have ht' : t < 1 := (div_lt_one hd).2 (by exact_mod_cast k.isLt |> Nat.succ_lt_succ)
  rcases rel3 i j with h | h | h
  · exact hij h.symm
  · have he := same_tri h ht ht' hqi hqj
    exact boundary_point j t (he ▸ hp)
  · have hji : i = j+1 := by rw [h, e21]
    have he := same_tri hji ht ht' hqj hqi
    exact boundary_point i t (he ▸ hp)

end Team4.Canonical

namespace Team4.Canonical
open OMA.S_oeis_a356984 Team4.Crossings

private theorem endpoints_ne (n : ℕ) (k : Fin n) (i : Fin 3) :
    innerVert n k i ≠ innerVert n k (i+1) := by
  simp only [vert_eq]
  intro h
  have he := L_inj h
  let t : ℝ := ((k.val+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)
  change P i t = P (i+1) t at he
  have hd : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have ht : 0 < t := div_pos (by positivity) hd
  have ht' : t < 1 := (div_lt_one hd).2 (by exact_mod_cast k.isLt |> Nat.succ_lt_succ)
  have h0 : (0 : Fin 3)+1=1 := by decide
  have h1 : (1 : Fin 3)+1=2 := by decide
  fin_cases i <;> simp [P, h0, h1, Prod.mk.injEq] at he <;> linarith

theorem side_crosses (n : ℕ) (e : Fin n × Fin 3)
    (x : ℝ × ℝ) (hx : x ∈ openTri) (hz : side n e x = 0)
    (V : Set (ℝ × ℝ)) (hV : IsOpen V) (hxV : x ∈ V) :
    (∃ y ∈ openTri ∩ V, 0 < side n e y) ∧
      (∃ y ∈ openTri ∩ V, side n e y < 0) := by
  let a := innerVert n e.1 e.2
  let b := innerVert n e.1 (e.2+1)
  let d : ℝ × ℝ := (a.2-b.2,b.1-a.1)
  let g : ℝ → ℝ × ℝ := fun r => x+r • d
  have hg : Continuous g := by dsimp [g]; fun_prop
  have h0 : 0 ∈ g ⁻¹' (openTri ∩ V) := by
    change g 0 ∈ openTri ∩ V
    simpa [g] using (show x ∈ openTri ∩ V from ⟨hx,hxV⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ((openTri_open.inter hV).preimage hg) 0 h0
  have hpos : 0 < (b.1-a.1)^2+(b.2-a.2)^2 := by
    by_contra! h
    have h1 : b.1=a.1 := by nlinarith [sq_nonneg (b.2-a.2)]
    have h2 : b.2=a.2 := by nlinarith [sq_nonneg (b.1-a.1)]
    exact endpoints_ne n e.1 e.2 (Prod.ext h1.symm h2.symm)
  have he (r : ℝ) : side n e (g r) = r*((b.1-a.1)^2+(b.2-a.2)^2) := by
    change F a b x = 0 at hz
    change F a b (g r) = _
    dsimp [g,d]
    unfold F at hz ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination hz
  have plus : ε/2 ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < ε/2)]
    linarith
  have minus : -(ε/2) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith : 0 < ε/2)]
    linarith
  exact ⟨⟨g (ε/2), hball plus, by
      rw [he]; exact mul_pos (by linarith) hpos⟩,
    ⟨g (-(ε/2)), hball minus, by rw [he]; exact mul_neg_of_neg_of_pos (by linarith) hpos⟩⟩

end Team4.Canonical

namespace Team4.Canonical
open OMA.S_oeis_a356984 Team4.Crossings

private theorem crossInterior_of_signs (n : ℕ) (j k : Fin n) (i l : Fin 3)
    (s t : ℝ)
    (hs : 0 < s) (hs' : s < 1)
    (hjs : s = ((j.val+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ))
    (hkt : t = ((k.val+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ))
    (h1 : F (P l t) (P (l+1) t) (P i s) *
          F (P l t) (P (l+1) t) (P (i+1) s) < 0)
    (h2 : F (P i s) (P (i+1) s) (P l t) *
          F (P i s) (P (i+1) s) (P (l+1) t) < 0) :
    ∃ p ∈ openTri, side n (j,i) p = 0 ∧ side n (k,l) p = 0 := by
  let q := xpt (P i s) (P (i+1) s) (P l t) (P (l+1) t)
  obtain ⟨hmj, hmk, _⟩ := cross h1 h2
  obtain ⟨r0, r1, req⟩ := ratio_mem h1
  have r0' := lt_of_le_of_ne r0 (by
    intro hr
    rw [← hr, zero_mul] at req
    rw [← req, zero_mul] at h1
    exact (lt_irrefl 0) h1)
  have r1' := lt_of_le_of_ne r1 (by
    intro hr
    rw [hr, one_mul] at req
    have he : F (P l t) (P (l+1) t) (P (i+1) s) = 0 := by linarith only [req]
    rw [he, mul_zero] at h1
    exact (lt_irrefl 0) h1)
  have hp : L q ∈ openTri := strict_chord_point i s _ hs hs' r0' r1'
  refine ⟨L q, hp, (mem_edge_iff_side_zero n (j,i) (L q) hp).mp ?_,
      (mem_edge_iff_side_zero n (k,l) (L q) hp).mp ?_⟩
  · simp only [innerEdge, vert_eq, ← hjs, seg_L]
    exact ⟨q, hmj, rfl⟩
  · simp only [innerEdge, vert_eq, ← hkt, seg_L]
    exact ⟨q, hmk, rfl⟩

theorem crosses_iff (n : ℕ) (j k : Fin n) (hjk : j < k) (i l : Fin 3) :
    (∃ p ∈ openTri, side n (j,i) p = 0 ∧ side n (k,l) p = 0) ↔
    l = i ∨ l = i+2 := by
  let s : ℝ := ((j.val+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)
  let t : ℝ := ((k.val+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)
  have hd : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hs : 0 < s := div_pos (by positivity) hd
  have hst : s < t := div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hjk) hd
  have ht : t < 1 := (div_lt_one hd).2 (by exact_mod_cast Nat.succ_lt_succ k.isLt)
  constructor
  · rintro ⟨p,hp,hj,hk⟩
    rcases rel3 i l with he | he | he
    · exact Or.inl he
    · subst l
      exact False.elim ((exactPairIntersections n j k hjk i).2.2 p
        ((mem_edge_iff_side_zero n (j,i) p hp).mpr hj)
        ((mem_edge_iff_side_zero n (k,i+1) p hp).mpr hk))
    · exact Or.inr he
  · rintro (he | he)
    · subst l
      exact crossInterior_of_signs n j k i i s t hs (hst.trans ht) rfl rfl
        (cross_same i hs hst ht).1 (cross_same i hs hst ht).2
    · subst l
      have hc := cross_adj (i := i+2) (i' := i) (e21 i).symm hs hst ht
      exact crossInterior_of_signs n j k i (i+2) s t hs (hst.trans ht) rfl rfl hc.2 hc.1

theorem no_triple_side (n : ℕ) (hs : OnlySimpleIntersections n) (p : ℝ × ℝ)
    (hp : p ∈ openTri) (e f g : Fin n × Fin 3) (hef : e ≠ f) (heg : e ≠ g)
    (hfg : f ≠ g) (he : side n e p = 0) (hf : side n f p = 0)
    (hg : side n g p = 0) : False :=
  hs p e f g hef heg hfg ⟨(mem_edge_iff_side_zero n e p hp).mpr he,
    (mem_edge_iff_side_zero n f p hp).mpr hf, (mem_edge_iff_side_zero n g p hp).mpr hg⟩

end Team4.Canonical

namespace Team4.Canonical
open OMA.S_oeis_a356984 Team4.Crossings

theorem common_zero_unique (n : ℕ) (e f : Fin n × Fin 3) (hef : e ≠ f)
    (p q : ℝ × ℝ) (hp : p ∈ openTri) (hq : q ∈ openTri)
    (hep : side n e p = 0) (hfp : side n f p = 0)
    (heq : side n e q = 0) (hfq : side n f q = 0) : p = q := by
  rcases e with ⟨j,i⟩
  rcases f with ⟨k,l⟩
  have earlier (j k : Fin n) (i l : Fin 3) (hjk : j < k)
      (hpj : side n (j,i) p = 0) (hpk : side n (k,l) p = 0)
      (hqj : side n (j,i) q = 0) (hqk : side n (k,l) q = 0) : p = q := by
    have pa := (mem_edge_iff_side_zero n (j,i) p hp).mpr hpj
    have pb := (mem_edge_iff_side_zero n (k,l) p hp).mpr hpk
    have qa := (mem_edge_iff_side_zero n (j,i) q hq).mpr hqj
    have qb := (mem_edge_iff_side_zero n (k,l) q hq).mpr hqk
    have hcases := (crosses_iff n j k hjk i l).mp ⟨p,hp,hpj,hpk⟩
    have huniq : ∃! r, r ∈ innerEdge n j i ∧ r ∈ innerEdge n k l := by
      rcases hcases with hl | hl
      · subst l
        exact (exactPairIntersections n j k hjk i).1
      · subst l
        exact (exactPairIntersections n j k hjk i).2.1
    obtain ⟨r, _, hu⟩ := huniq
    exact (hu p ⟨pa,pb⟩).trans (hu q ⟨qa,qb⟩).symm
  rcases lt_trichotomy j k with hh | hh | hh
  · exact earlier j k i l hh hep hfp heq hfq
  · subst k
    exact (sameTriangle_no_common_interior n j i l
      (fun h => hef (Prod.ext rfl h)) p hp hep hfp).elim
  · exact earlier k j l i hh hfp hep hfq heq


end Team4.Canonical

namespace Team4.Canonical
open OMA.S_oeis_a356984 Team4.Crossings

theorem trace_two_points (n : ℕ) (e : Fin n × Fin 3) :
    ∃ p q : ℝ × ℝ, p ∈ openTri ∧ q ∈ openTri ∧ p ≠ q ∧
      side n e p = 0 ∧ side n e q = 0 := by
  let t : ℝ := ((e.1.val+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)
  let a := P e.2 t
  let b := P (e.2+1) t
  have hd : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have ht : 0 < t := div_pos (by positivity) hd
  have ht' : t < 1 := (div_lt_one hd).2 (by exact_mod_cast Nat.succ_lt_succ e.1.isLt)
  let p : ℝ × ℝ := a+(1/3 : ℝ) • (b-a)
  let q : ℝ × ℝ := a+(2/3 : ℝ) • (b-a)
  have hp : L p ∈ openTri := strict_chord_point e.2 t _ ht ht' (by norm_num) (by norm_num)
  have hq : L q ∈ openTri := strict_chord_point e.2 t _ ht ht' (by norm_num) (by norm_num)
  have hpSeg : p ∈ segment ℝ a b := mem_seg.2 ⟨_, by norm_num, by norm_num, rfl⟩
  have hqSeg : q ∈ segment ℝ a b := mem_seg.2 ⟨_, by norm_num, by norm_num, rfl⟩
  refine ⟨L p, L q, hp, hq, ?_, (mem_edge_iff_side_zero n e (L p) hp).mp ?_,
    (mem_edge_iff_side_zero n e (L q) hq).mp ?_⟩
  · intro he
    have he' := L_inj he
    have h1 := congrArg Prod.fst he'
    have h2 := congrArg Prod.snd he'
    change a.1+(1/3)*(b.1-a.1) = a.1+(2/3)*(b.1-a.1) at h1
    change a.2+(1/3)*(b.2-a.2) = a.2+(2/3)*(b.2-a.2) at h2
    apply endpoints_ne n e.1 e.2
    simp only [vert_eq]
    exact congrArg L (Prod.ext (by linarith only [h1]) (by linarith only [h2]) : a=b)
  · simp only [innerEdge, vert_eq, seg_L]
    exact ⟨p, hpSeg, rfl⟩
  · simp only [innerEdge, vert_eq, seg_L]
    exact ⟨q, hqSeg, rfl⟩

theorem exists_nonzero_on_other_trace (n : ℕ) (e f : Fin n × Fin 3) (hef : e ≠ f) :
    ∃ p, side n e p = 0 ∧ side n f p ≠ 0 := by
  obtain ⟨p,q,hp,hq,hn,hpe,hqe⟩ := trace_two_points n e
  by_cases hpf : side n f p = 0
  · refine ⟨q,hqe,fun hqf => ?_⟩
    exact hn (common_zero_unique n e f hef p q hp hq hpe hpf hqe hqf)
  · exact ⟨p,hpe,hpf⟩

end Team4.Canonical

namespace Team5.Insertion

open Set Finset
open scoped Classical

variable {ι E : Type*} [DecidableEq ι]

noncomputable def positiveIndices (s : Finset ι) (f : ι → E → ℝ) (x : E) : Finset ι :=
  by classical exact s.filter fun i => 0 < f i x

def Avoids (s : Finset ι) (f : ι → E → ℝ) (x : E) : Prop :=
  ∀ i ∈ s, f i x ≠ 0

/-- The realized sign patterns of the lines in s, with positive signs recorded as a subset. -/
noncomputable def patterns (U : Set E) (s : Finset ι) (f : ι → E → ℝ) : Finset (Finset ι) :=
  by classical
     exact s.powerset.filter fun p => ∃ x ∈ U, Avoids s f x ∧ p = positiveIndices s f x

omit [DecidableEq ι] in
theorem mem_patterns {U : Set E} {s : Finset ι} {f : ι → E → ℝ} {p : Finset ι} :
    p ∈ patterns U s f ↔ ∃ x ∈ U, Avoids s f x ∧ p = positiveIndices s f x := by
  classical
  rw [patterns, Finset.mem_filter]
  refine ⟨And.right, ?_⟩
  rintro ⟨x,hx,ha,rfl⟩
  exact ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), x,hx,ha,rfl⟩

omit [DecidableEq ι] in
theorem pattern_subset {U : Set E} {s : Finset ι} {f : ι → E → ℝ} {p : Finset ι}
    (h : p ∈ patterns U s f) : p ⊆ s := by
  obtain ⟨x,_,_,rfl⟩ := mem_patterns.mp h
  exact Finset.filter_subset _ _

theorem patterns_union (U V : Set E) (s : Finset ι) (f : ι → E → ℝ) :
    patterns (U ∪ V) s f = patterns U s f ∪ patterns V s f := by
  ext p
  simp only [Finset.mem_union, mem_patterns]
  constructor
  · rintro ⟨x,hx,ha,hp⟩
    exact hx.elim (fun h => Or.inl ⟨x,h,ha,hp⟩) (fun h => Or.inr ⟨x,h,ha,hp⟩)
  · rintro (⟨x,hx,ha,hp⟩ | ⟨x,hx,ha,hp⟩)
    · exact ⟨x,Or.inl hx,ha,hp⟩
    · exact ⟨x,Or.inr hx,ha,hp⟩

def up (f : E → ℝ) : Set E := {x | 0 < f x}
def down (f : E → ℝ) : Set E := {x | f x < 0}
def zeroSet (f : E → ℝ) : Set E := {x | f x = 0}

theorem pattern_insert (U : Set E) (s : Finset ι) (f : ι → E → ℝ) (i : ι) :
    patterns U (insert i s) f =
      patterns (U ∩ down (f i)) s f ∪ (patterns (U ∩ up (f i)) s f).image (insert i) := by
  classical
  have aux (x : E) : positiveIndices (insert i s) f x =
      if x ∈ up (f i) then insert i (positiveIndices s f x) else positiveIndices s f x := by
    change (insert i s).filter _ = _
    rw [Finset.filter_insert]
    rfl
  ext p
  simp only [Finset.mem_union, Finset.mem_image, mem_patterns]
  constructor
  · rintro ⟨x,hx,ha,hp⟩
    have hi := ha i (Finset.mem_insert_self ..)
    have hs : Avoids s f x := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rcases lt_or_gt_of_ne hi with hn | ht
    · left
      exact ⟨x,⟨hx,hn⟩,hs,hp.trans (by rw [aux,if_neg (show ¬ x ∈ up (f i) from not_lt_of_ge hn.le)])⟩
    · right
      refine ⟨positiveIndices s f x, ⟨x,⟨hx,ht⟩,hs,rfl⟩, ?_⟩
      rw [hp,aux,if_pos (show x ∈ up (f i) from ht)]
  · rintro (⟨x,⟨hx,hn⟩,hs,hp⟩ | ⟨q,⟨x,⟨hx,ht⟩,hs,hq⟩,hp⟩)
    · change f i x < 0 at hn
      refine ⟨x,hx,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ne_of_lt hn
        · exact hs _ hj
      · rwa [aux,if_neg (show ¬ x ∈ up (f i) from not_lt_of_ge hn.le)]
    · refine ⟨x,hx,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ne_of_gt ht
        · exact hs _ hj
      · rw [← hp,hq,aux,if_pos ht]

theorem card_pattern_insert (U : Set E) (s : Finset ι) (f : ι → E → ℝ) (i : ι) (hi : i ∉ s) :
    (patterns U (insert i s) f).card =
      (patterns (U ∩ down (f i)) s f).card + (patterns (U ∩ up (f i)) s f).card := by
  classical
  rw [pattern_insert, Finset.card_union_of_disjoint, Finset.card_image_iff.mpr]
  · intro p hp q hq he
    have hnp : i ∉ p := fun h => hi (pattern_subset hp h)
    have hnq : i ∉ q := fun h => hi (pattern_subset hq h)
    simpa [Finset.erase_insert hnp, Finset.erase_insert hnq] using congrArg (fun r : Finset ι => r.erase i) he
  · apply Finset.disjoint_left.mpr
    intro p hp hpi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hpi
    exact hi (pattern_subset hp (Finset.mem_insert_self ..))

section Geometry

variable [AddCommGroup E] [Module ℝ E]

/-- The usual real affine line, with a parameter measured from x. -/
def along (x y : E) (t : ℝ) : E := x + t • (y - x)

def AffineLaw (f : E → ℝ) : Prop :=
  ∀ x y t, f (along x y t) = (1 - t) * f x + t * f y

theorem along_mem {U : Set E} (hU : Convex ℝ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : along x y t ∈ U := by
  apply hU.segment_subset hx hy
  rw [segment_eq_image']
  exact ⟨t, ⟨h₀,h₁⟩, rfl⟩

/-- A cut has points of either sign in every neighborhood of each zero in the domain. -/
def Crosses [TopologicalSpace E] (U : Set E) (g : E → ℝ) : Prop :=
  ∀ x ∈ U, g x = 0 → ∀ V : Set E, IsOpen V → x ∈ V →
    (∃ y ∈ U ∩ V, 0 < g y) ∧ (∃ y ∈ U ∩ V, g y < 0)

variable [TopologicalSpace E]

private def sameSigns (s : Finset ι) (f : ι → E → ℝ) (x : E) : Set E :=
  ⋂ j ∈ s, if 0 < f j x then up (f j) else down (f j)

omit [DecidableEq ι] [AddCommGroup E] [Module ℝ E] in
private theorem open_sameSigns (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hc : ∀ j, Continuous (f j)) : IsOpen (sameSigns s f x) := by
  unfold sameSigns
  refine isOpen_biInter_finset fun j _ => ?_
  split
  · exact isOpen_lt continuous_const (hc j)
  · exact isOpen_lt (hc j) continuous_const

omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] in
private theorem mem_sameSigns (s : Finset ι) (f : ι → E → ℝ) (x y : E)
    (_hx : Avoids s f x) :
    y ∈ sameSigns s f x ↔ Avoids s f y ∧ positiveIndices s f y = positiveIndices s f x := by
  classical
  simp only [sameSigns, Set.mem_iInter]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      have hh := h j hj
      split at hh
      · exact ne_of_gt hh
      · exact ne_of_lt hh
    · ext j
      simp only [positiveIndices, Finset.mem_filter]
      by_cases hj : j ∈ s
      · have hh := h j hj
        by_cases hp : 0 < f j x
        · rw [if_pos hp] at hh
          simp [hj, hp, show 0 < f j y from hh]
        · rw [if_neg hp] at hh
          simp [hj, hp, not_lt_of_ge (show f j y < 0 from hh).le]
      · simp [hj]
  · rintro ⟨ha, he⟩ j hj
    have hsign : 0 < f j y ↔ 0 < f j x := by
      have := Finset.ext_iff.mp he j
      simpa only [positiveIndices, Finset.mem_filter, hj, true_and] using this
    by_cases hp : 0 < f j x
    · rw [if_pos hp]
      exact hsign.mpr hp
    · rw [if_neg hp]
      exact lt_of_le_of_ne (le_of_not_gt (fun h => hp (hsign.mp h))) (ha j hj)

omit [AddCommGroup E] [Module ℝ E] in
theorem patterns_sides_union (U : Set E) (s : Finset ι) (f : ι → E → ℝ) (i : ι)
    (hc : ∀ j, Continuous (f j)) (hcross : Crosses U (f i)) :
    patterns (U ∩ down (f i)) s f ∪ patterns (U ∩ up (f i)) s f = patterns U s f := by
  ext p
  simp only [Finset.mem_union, mem_patterns]
  constructor
  · rintro (⟨x,⟨hx,_⟩,ha,he⟩ | ⟨x,⟨hx,_⟩,ha,he⟩)
    all_goals exact ⟨x,hx,ha,he⟩
  · rintro ⟨x,hx,ha,he⟩
    rcases lt_trichotomy (f i x) 0 with hn | hz | hp
    · exact Or.inl ⟨x,⟨hx,hn⟩,ha,he⟩
    · have hself : x ∈ sameSigns s f x := (mem_sameSigns s f x x ha).mpr ⟨ha,rfl⟩
      obtain ⟨⟨y,⟨hy,hs⟩,hp⟩,_⟩ := hcross x hx hz _ (open_sameSigns s f x hc) hself
      obtain ⟨hay,hey⟩ := (mem_sameSigns s f x y ha).mp hs
      exact Or.inr ⟨y,⟨hy,hp⟩,hay,he.trans hey.symm⟩
    · exact Or.inr ⟨x,⟨hx,hp⟩,ha,he⟩

theorem patterns_sides_inter (U : Set E) (s : Finset ι) (f : ι → E → ℝ) (i : ι)
    (hU : Convex ℝ U) (hc : ∀ j, Continuous (f j))
    (hf : ∀ j, AffineLaw (f j)) (hcross : Crosses U (f i)) :
    patterns (U ∩ down (f i)) s f ∩ patterns (U ∩ up (f i)) s f =
      patterns (U ∩ zeroSet (f i)) s f := by
  ext p
  simp only [Finset.mem_inter, mem_patterns]
  constructor
  · rintro ⟨⟨x,⟨hx,hn⟩,hax,he⟩,⟨y,⟨hy,hp⟩,hay,hey⟩⟩
    change f i x < 0 at hn
    change 0 < f i y at hp
    let t := (- f i x) / (f i y - f i x)
    have hd : 0 < f i y - f i x := by linarith
    have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    let z := along x y t
    have hz : z ∈ U := along_mem hU hx hy ht ht'
    have hil : f i z = 0 := by
      change f i (along x y t) = 0
      rw [hf i]
      have heq : t * (f i y - f i x) = - f i x := div_mul_cancel₀ _ hd.ne'
      linarith only [heq, mul_sub t (f i y) (f i x), sub_mul 1 t (f i x), one_mul (f i x)]
    have hsy : y ∈ sameSigns s f x :=
      (mem_sameSigns s f x y hax).mpr ⟨hay,hey.symm.trans he⟩
    have hsz : z ∈ sameSigns s f x := by
      simp only [sameSigns, Set.mem_iInter] at hsy ⊢
      intro j hj
      have hsign := hsy j hj
      have hfj : f j z = (1-t) * f j x + t * f j y := hf j x y t
      by_cases hpx : 0 < f j x
      · rw [if_pos hpx] at hsign ⊢
        change 0 < f j z
        have hpy : 0 < f j y := hsign
        rcases lt_or_ge t 1 with hlt | hge
        · rw [hfj]
          exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hpx) (mul_nonneg ht hpy.le)
        · have heq : t = 1 := le_antisymm ht' hge
          simpa [heq] using hfj.symm ▸ (show 0 < (1-t)*f j x+t*f j y by simpa [heq] using hpy)
      · rw [if_neg hpx] at hsign ⊢
        change f j z < 0
        have hnx : f j x < 0 := lt_of_le_of_ne (le_of_not_gt hpx) (hax j hj)
        have hny : f j y < 0 := hsign
        rcases lt_or_ge t 1 with hlt | hge
        · rw [hfj]
          exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hnx)
            (mul_nonpos_of_nonneg_of_nonpos ht hny.le)
        · have heq : t = 1 := le_antisymm ht' hge
          simpa [hfj,heq] using hny
    obtain ⟨haz,hez⟩ := (mem_sameSigns s f x z hax).mp hsz
    exact ⟨z,⟨hz,hil⟩,haz,he.trans hez.symm⟩
  · rintro ⟨x,⟨hx,hz⟩,ha,he⟩
    have hself : x ∈ sameSigns s f x := (mem_sameSigns s f x x ha).mpr ⟨ha,rfl⟩
    obtain ⟨⟨y,⟨hy,hsy⟩,hp⟩,⟨z,⟨hz',hsz⟩,hn⟩⟩ :=
      hcross x hx hz _ (open_sameSigns s f x hc) hself
    obtain ⟨hay,hey⟩ := (mem_sameSigns s f x y ha).mp hsy
    obtain ⟨haz,hez⟩ := (mem_sameSigns s f x z ha).mp hsz
    exact ⟨⟨z,⟨hz',hn⟩,haz,he.trans hez.symm⟩,⟨y,⟨hy,hp⟩,hay,he.trans hey.symm⟩⟩

/-- The number of new regions is the number of sign patterns on the new chord
after deleting its intersection points with the existing lines. -/
theorem card_patterns_insert (U : Set E) (s : Finset ι) (f : ι → E → ℝ) (i : ι)
    (hi : i ∉ s) (hU : Convex ℝ U) (hc : ∀ j, Continuous (f j))
    (hf : ∀ j, AffineLaw (f j)) (hcross : Crosses U (f i)) :
    (patterns U (insert i s) f).card =
      (patterns U s f).card + (patterns (U ∩ zeroSet (f i)) s f).card := by
  rw [card_pattern_insert U s f i hi,
    ← Finset.card_union_add_card_inter,
    patterns_sides_union U s f i hc hcross,
    patterns_sides_inter U s f i hU hc hf hcross]

end Geometry

omit [DecidableEq ι] in
theorem patterns_empty_indices (U : Set E) (f : ι → E → ℝ) (hU : U.Nonempty) :
    patterns U ∅ f = {∅} := by
  classical
  ext p
  simp only [mem_patterns, Finset.mem_singleton, Avoids, Finset.notMem_empty, false_implies,
    implies_true, true_and, positiveIndices, Finset.filter_empty]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => let ⟨x,hx⟩ := hU; ⟨x,hx,h⟩⟩

omit [DecidableEq ι] in
private theorem card_patterns_zero_subsingleton (W : Set E) (s : Finset ι)
    (f : ι → E → ℝ) (hs : W.Subsingleton) (ha : ∀ x ∈ W, Avoids s f x) :
    (patterns W s f).card = if W.Nonempty then 1 else 0 := by
  classical
  split_ifs with hn
  · obtain ⟨x,hx⟩ := hn
    have h : patterns W s f = {positiveIndices s f x} := by
      ext p
      simp only [mem_patterns, Finset.mem_singleton]
      exact ⟨fun ⟨y,hy,_,he⟩ => (hs hy hx) ▸ he, fun he => ⟨x,hx,ha x hx,he⟩⟩
    simp [h]
  · have h : patterns W s f = ∅ := by
      ext p
      simp only [mem_patterns, Finset.notMem_empty, iff_false]
      exact fun ⟨x,hx,_,_⟩ => hn ⟨x,hx⟩
    simp [h]

section Chords

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- If each cut meets a convex trace in at most one point, with distinct
intersection points, the number of surviving trace patterns is one plus
the number of cuts with an intersection. -/
theorem card_trace_patterns (W : Set E) (s : Finset ι) (f : ι → E → ℝ)
    (hW : Convex ℝ W) (hne : W.Nonempty)
    (hc : ∀ j, Continuous (f j)) (hf : ∀ j, AffineLaw (f j))
    (hx : ∀ j ∈ s, Crosses W (f j))
    (hunique : ∀ j ∈ s, (W ∩ zeroSet (f j)).Subsingleton)
    (hdist : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ x ∈ W, f j x = 0 → f k x ≠ 0) :
    (patterns W s f).card = 1 + (s.filter fun j => (W ∩ zeroSet (f j)).Nonempty).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [patterns_empty_indices W f hne]
  | @insert j s hj ih =>
    rw [card_patterns_insert W s f j hj hW hc hf (hx _ (Finset.mem_insert_self ..)),
      ih (fun k hk => hx _ (Finset.mem_insert_of_mem hk))
        (fun k hk => hunique _ (Finset.mem_insert_of_mem hk))
        (fun k hk l hl => hdist _ (Finset.mem_insert_of_mem hk) _ (Finset.mem_insert_of_mem hl)),
      card_patterns_zero_subsingleton _ _ _ (hunique _ (Finset.mem_insert_self ..))]
    · rw [Finset.filter_insert]
      by_cases hjW : (W ∩ zeroSet (f j)).Nonempty
      · rw [if_pos hjW, if_pos hjW, Finset.card_insert_of_notMem]
        · omega
        · exact fun h => hj (Finset.mem_filter.mp h).1
      · simp [hjW]
    · intro x hx' k hk
      exact hdist j (Finset.mem_insert_self ..) k (Finset.mem_insert_of_mem hk)
        (fun e => hj (e.symm ▸ hk)) x hx'.1 hx'.2

/-- Inserting a chord meeting the domain adds one region plus one region
for each distinct intersection with an earlier chord. -/
theorem card_patterns_insert_of_simple (U : Set E) (s : Finset ι) (f : ι → E → ℝ)
    (i : ι) (hi : i ∉ s) (hU : Convex ℝ U)
    (hc : ∀ j, Continuous (f j)) (hf : ∀ j, AffineLaw (f j))
    (hcross : Crosses U (f i))
    (htrace : Convex ℝ (U ∩ zeroSet (f i))) (hne : (U ∩ zeroSet (f i)).Nonempty)
    (hx : ∀ j ∈ s, Crosses (U ∩ zeroSet (f i)) (f j))
    (hunique : ∀ j ∈ s, (U ∩ zeroSet (f i) ∩ zeroSet (f j)).Subsingleton)
    (hdist : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ x ∈ U ∩ zeroSet (f i), f j x = 0 → f k x ≠ 0) :
    (patterns U (insert i s) f).card = (patterns U s f).card +
      (1 + (s.filter fun j => (U ∩ zeroSet (f i) ∩ zeroSet (f j)).Nonempty).card) := by
  rw [card_patterns_insert U s f i hi hU hc hf hcross,
    card_trace_patterns _ _ _ htrace hne hc hf hx hunique hdist]

omit [TopologicalSpace E] in
theorem convex_zeroSet (f : E → ℝ) (hf : AffineLaw f) : Convex ℝ (zeroSet f) := by
  apply convex_iff_segment_subset.mpr
  intro x hx y hy z hz
  rw [segment_eq_image'] at hz
  obtain ⟨t, _, rfl⟩ := hz
  change f x = 0 at hx
  change f y = 0 at hy
  change f (along x y t) = 0
  rw [hf, hx, hy]
  ring

variable [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- On the intersection of an open set and an affine flat, a function
crosses at its zeros whenever it takes a nonzero value somewhere on the flat. -/
theorem crosses_open_inter (U L : Set E) (hU : IsOpen U)
    (hL : ∀ x ∈ L, ∀ y ∈ L, ∀ t : ℝ, along x y t ∈ L)
    (f : E → ℝ) (hf : AffineLaw f) (hne : ∃ y ∈ L, f y ≠ 0) :
    Crosses (U ∩ L) f := by
  intro x hx hzero V hV hxV
  obtain ⟨y,hy,hny⟩ := hne
  have hc : Continuous (along x y) := continuous_const.add (continuous_id.smul continuous_const)
  have ho : IsOpen (along x y ⁻¹' (U ∩ V)) := (hU.inter hV).preimage hc
  have h0 : (0 : ℝ) ∈ along x y ⁻¹' (U ∩ V) := by
    change along x y 0 ∈ U ∩ V
    simpa [along] using (show x ∈ U ∩ V from ⟨hx.1,hxV⟩)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  have hpos : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hneg : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
    linarith
  have hm (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) : along x y t ∈ (U ∩ L) ∩ V :=
    ⟨⟨(hball ht).1, hL x hx.2 y hy t⟩, (hball ht).2⟩
  have he (t : ℝ) : f (along x y t) = t * f y := by rw [hf, hzero, mul_zero, zero_add]
  rcases lt_or_gt_of_ne hny with hn | hp
  · refine ⟨⟨_,hm _ hneg,?_⟩,⟨_,hm _ hpos,?_⟩⟩
    · rw [he]
      exact mul_pos_of_neg_of_neg (by linarith) hn
    · rw [he]
      exact mul_neg_of_pos_of_neg (by linarith) hn
  · refine ⟨⟨_,hm _ hpos,?_⟩,⟨_,hm _ hneg,?_⟩⟩
    · rw [he]
      exact mul_pos (by linarith) hp
    · rw [he]
      exact mul_neg_of_neg_of_pos (by linarith) hp

end Chords

section Components

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable [ContinuousAdd E] [ContinuousSMul ℝ E]

private theorem mix_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : 0 < (1-t)*a+t*b := by
  rcases lt_or_eq_of_le h₁ with h | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg h₀ hb.le)
  · simpa using hb

omit [DecidableEq ι] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
private theorem convex_sameSigns (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i, AffineLaw (f i)) : Convex ℝ (sameSigns s f x) := by
  unfold sameSigns
  refine convex_iInter₂ (fun j _ => ?_)
  split
  · apply convex_iff_segment_subset.mpr
    intro a ha b hb c hc
    rw [segment_eq_image'] at hc
    obtain ⟨t,⟨h₀,h₁⟩,rfl⟩ := hc
    change 0 < f j (along a b t)
    rw [hf j]
    exact mix_pos ha hb h₀ h₁
  · apply convex_iff_segment_subset.mpr
    intro a ha b hb c hc
    rw [segment_eq_image'] at hc
    obtain ⟨t,⟨h₀,h₁⟩,rfl⟩ := hc
    change f j (along a b t) < 0
    rw [hf j]
    have h := mix_pos (neg_pos.mpr (show f j a < 0 from ha))
      (neg_pos.mpr (show f j b < 0 from hb)) h₀ h₁
    linarith only [h, mul_neg (1-t) (f j a), mul_neg t (f j b)]

/-- The sign-pattern count is the cardinality of the connected components
of the actual open complement, without changing the topology or the count. -/
theorem card_components_eq_patterns (U : Set E) (s : Finset ι) (f : ι → E → ℝ)
    (hU : Convex ℝ U) (hc : ∀ i, Continuous (f i)) (hf : ∀ i, AffineLaw (f i)) :
    Nat.card (ConnectedComponents {x : E // x ∈ U ∧ Avoids s f x}) =
      (patterns U s f).card := by
  classical
  let W : Set E := {x | x ∈ U ∧ Avoids s f x}
  let ff : (↑s : Type _) → E → ℝ := fun i => f i.1
  have hcell (x : W) :
      Team4.signCell W ff x.1 = U ∩ sameSigns s f x.1 := by
    ext y
    rw [Set.mem_inter_iff, mem_sameSigns s f x.1 y x.2.2]
    change (y ∈ W ∧ ∀ i : (↑s : Type _), _) ↔ _
    constructor
    · rintro ⟨hy, hs⟩
      refine ⟨hy.1,hy.2,?_⟩
      ext j
      simp only [positiveIndices, Finset.mem_filter]
      by_cases hj : j ∈ s
      · rcases hs ⟨j,hj⟩ with h | h
        · simp [hj, show 0 < f j x.1 from h.1, show 0 < f j y from h.2]
        · simp [hj, not_lt_of_ge (show f j x.1 < 0 from h.1).le,
            not_lt_of_ge (show f j y < 0 from h.2).le]
      · simp [hj]
    · rintro ⟨hy,havo,he⟩
      refine ⟨⟨hy,havo⟩,?_⟩
      intro j
      have hsign : 0 < f j.1 y ↔ 0 < f j.1 x.1 := by
        have := Finset.ext_iff.mp he j.1
        simpa only [positiveIndices, Finset.mem_filter, j.2, true_and] using this
      rcases lt_or_gt_of_ne (x.2.2 j.1 j.2) with hn | hp
      · exact Or.inr ⟨hn,lt_of_le_of_ne (le_of_not_gt (fun h => (not_lt_of_ge hn.le) (hsign.mp h))) (havo _ j.2)⟩
      · exact Or.inl ⟨hp,hsign.mpr hp⟩
  have hcomp (x : W) : connectedComponentIn W x.1 = U ∩ sameSigns s f x.1 := by
    rw [← hcell x]
    apply Team4.component_eq_signCell W ff x.1 x.2
    · intro y hy i
      exact hy.2 i.1 i.2
    · intro i
      exact hc i.1
    · rw [hcell]
      exact hU.inter (convex_sameSigns s f x.1 hf)

  let P := (↑(patterns U s f) : Type _)
  let toPat : W → P := fun x =>
    ⟨positiveIndices s f x.1, mem_patterns.mpr ⟨x.1,x.2.1,x.2.2,rfl⟩⟩
  have equivFiber (x y : W) :
      (ConnectedComponents.mk x = ConnectedComponents.mk y) ↔ toPat x = toPat y := by
    rw [ConnectedComponents.coe_eq_coe']
    have hmem : x ∈ connectedComponent y ↔ x.1 ∈ connectedComponentIn W y.1 := by
      rw [connectedComponentIn_eq_image y.2]
      constructor
      · exact fun h => ⟨x,h,rfl⟩
      · rintro ⟨z,hz,he⟩
        exact (show z = x from Subtype.ext he) ▸ hz
    rw [hmem, hcomp, Set.mem_inter_iff, mem_sameSigns s f y.1 x.1 y.2.2]
    simp only [x.2.1, x.2.2, true_and]
    constructor
    · intro h
      apply Subtype.ext
      exact h
    · intro h
      exact congrArg Subtype.val h
  let lift : ConnectedComponents W → P :=
    Quotient.lift toPat (fun x y h => (equivFiber x y).mp (Quotient.sound h))
  have onMk (x : W) : lift (ConnectedComponents.mk x) = toPat x := rfl
  have bij : Function.Bijective lift := by
    constructor
    · intro x y h
      obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe x
      obtain ⟨b,rfl⟩ := ConnectedComponents.surjective_coe y
      exact (equivFiber a b).mpr (by simpa only [onMk] using h)
    · intro p
      obtain ⟨x,hx,ha,he⟩ := mem_patterns.mp p.2
      refine ⟨ConnectedComponents.mk (⟨x,hx,ha⟩ : W), ?_⟩
      rw [onMk]
      exact Subtype.ext he.symm
  have hnat := Nat.card_congr (Equiv.ofBijective lift bij)
  change Nat.card (ConnectedComponents W) = _
  exact hnat.trans (by simp [P, Nat.card_eq_fintype_card])

end Components

end Team5.Insertion

open OMA.S_oeis_a356984

namespace Team4

theorem exactTriple (n : ℕ) (hn : 3 < n) (hmod : (n+1)%3=0) :
    ¬ OnlySimpleIntersections n := by
  set h := (n+1)/3 with hh
  have he : n+1 = 3*h := by omega
  have hh2 : 2 ≤ h := by omega
  let j : Fin n := ⟨h-2, by omega⟩
  let k : Fin n := ⟨h, by omega⟩
  let l : Fin n := ⟨2*h-1, by omega⟩
  have hj : j.val+1 = h-1 := by dsimp [j]; omega
  have hk : k.val+1 = h+1 := rfl
  have hl : l.val+1 = 2*h := by dsimp [l]; omega
  let H : ℝ := h
  have hH : 2 ≤ H := by dsimp [H]; exact_mod_cast hh2
  have hp : 0 < H := by linarith
  have hnR : ((n+1 : ℕ) : ℝ) = 3*H := by dsimp [H]; exact_mod_cast he
  have hjR : ((j.val+1 : ℕ) : ℝ) = H-1 := by rw [hj, Nat.cast_sub (by omega), Nat.cast_one]
  have hkR : ((k.val+1 : ℕ) : ℝ) = H+1 := by rw [hk, Nat.cast_add, Nat.cast_one]
  have hlR : ((l.val+1 : ℕ) : ℝ) = 2*H := by rw [hl, Nat.cast_mul, Nat.cast_ofNat]
  let Z : ℝ := (H^2-1)/(9*H^2)
  let Y : ℝ := (4*H^2+2)/(9*H^2)
  let p : ℝ × ℝ := (Y+Z/2, Z*(Real.sqrt 3/2))
  let wj : ℝ := (2*H-1)/(3*H)
  let wk : ℝ := (2*H+1)/(3*H)
  let wl : ℝ := (H^2-1)/(3*H^2)
  have wj0 : 0 ≤ wj := div_nonneg (by linarith) (by positivity)
  have wj1 : wj ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have wk0 : 0 ≤ wk := div_nonneg (by linarith) (by positivity)
  have wk1 : wk ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have wl0 : 0 ≤ wl := div_nonneg (by nlinarith) (by positivity)
  have wl1 : wl ≤ 1 := (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg H])
  have edgeJ : p ∈ innerEdge n j 0 := by
    refine ⟨wj, 1-wj, wj0, sub_nonneg.mpr wj1, by ring, ?_⟩
    apply Prod.ext <;>
      norm_num [innerVert, hjR, hnR, corner, show (0 : Fin 3)+1=1 by decide,
        show (1 : Fin 3)+1=2 by decide, p, Y, Z, wj] <;>
      field_simp [hp.ne'] <;> ring
  have edgeK : p ∈ innerEdge n k 0 := by
    refine ⟨wk, 1-wk, wk0, sub_nonneg.mpr wk1, by ring, ?_⟩
    apply Prod.ext <;>
      norm_num [innerVert, hkR, hnR, corner, show (0 : Fin 3)+1=1 by decide,
        show (1 : Fin 3)+1=2 by decide, p, Y, Z, wk] <;>
      field_simp [hp.ne'] <;> ring
  have edgeL : p ∈ innerEdge n l 2 := by
    refine ⟨wl, 1-wl, wl0, sub_nonneg.mpr wl1, by ring, ?_⟩
    apply Prod.ext <;>
      norm_num [innerVert, hlR, hnR, corner, show (2 : Fin 3)+1=0 by decide,
        show (0 : Fin 3)+1=1 by decide, p, Y, Z, wl] <;>
      field_simp [hp.ne'] <;> ring
  intro hs
  have hjk : (j, (0 : Fin 3)) ≠ (k, 0) := by
    intro e
    have ev := congrArg (fun x : Fin n × Fin 3 => x.1.val) e
    dsimp [j,k] at ev
    omega
  have hjl : (j, (0 : Fin 3)) ≠ (l, 2) := by
    intro e
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.snd e)
  have hkl : (k, (0 : Fin 3)) ≠ (l, 2) := by
    intro e
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.snd e)
  exact hs p (j, 0) (k, 0) (l, 2) hjk hjl hkl ⟨edgeJ, edgeK, edgeL⟩


end Team4

namespace Team4.Assembly
open OMA.S_oeis_a356984 Team4.Canonical Team5.Insertion Finset
open scoped Classical

abbrev Edge (n : ℕ) := Fin n × Fin 3

def hit (n : ℕ) (e f : Edge n) : Prop :=
  ∃ p ∈ openTri, side n e p = 0 ∧ side n f p = 0

theorem hit_symm (n : ℕ) (e f : Edge n) : hit n e f ↔ hit n f e := by
  constructor <;> rintro ⟨p,hp,a,b⟩ <;> exact ⟨p,hp,b,a⟩

theorem insert_card (n : ℕ) (hs : OnlySimpleIntersections n) (s : Finset (Edge n))
    (i : Edge n) (hi : i ∉ s) :
    (patterns openTri (insert i s) (side n)).card =
      (patterns openTri s (side n)).card + (1+(s.filter (hit n i)).card) := by
  have hne : (openTri ∩ zeroSet (side n i)).Nonempty := by
    obtain ⟨p,_,hp,_,_,hz,_⟩ := trace_two_points n i
    exact ⟨p,hp,hz⟩
  have htrace := openTri_convex.inter (convex_zeroSet _ (side_affine n i))
  have hx (j : Edge n) (hj : j ∈ s) : Crosses (openTri ∩ zeroSet (side n i)) (side n j) := by
    refine crosses_open_inter _ _ openTri_open ?_ _ (side_affine n j) ?_
    · intro x hx y hy t
      change side n i x = 0 at hx
      change side n i y = 0 at hy
      change side n i (along x y t) = 0
      rw [show side n i (along x y t) = _ from side_affine n i x y t, hx, hy]
      ring
    · exact exists_nonzero_on_other_trace n i j (fun e => hi (e.symm ▸ hj))
  have hu (j : Edge n) (hj : j ∈ s) :
      (openTri ∩ zeroSet (side n i) ∩ zeroSet (side n j)).Subsingleton := by
    rintro p ⟨⟨hp,hip⟩,hjp⟩ q ⟨⟨hq,hiq⟩,hjq⟩
    exact common_zero_unique n i j (fun e => hi (e.symm ▸ hj)) p q hp hq hip hjp hiq hjq
  have hd (j : Edge n) (hj : j ∈ s) (k : Edge n) (hk : k ∈ s)
      (hjk : j ≠ k) (x : ℝ × ℝ) (hp : x ∈ openTri ∩ zeroSet (side n i))
      (hz : side n j x = 0) : side n k x ≠ 0 :=
    fun hz' => no_triple_side n hs x hp.1 i j k (fun e => hi (e.symm ▸ hj))
      (fun e => hi (e.symm ▸ hk)) hjk hp.2 hz hz'
  rw [card_patterns_insert_of_simple _ _ _ i hi openTri_convex (side_continuous n)
    (side_affine n) (side_crosses n i) htrace hne hx hu hd]
  congr 3
  ext j
  simp only [Finset.mem_filter, hit, Set.Nonempty, Set.mem_inter_iff, zeroSet, Set.mem_ofPred_eq]
  tauto

noncomputable def pairs (n : ℕ) (s : Finset (Edge n)) : Finset (Edge n × Edge n) :=
  (s ×ˢ s).filter fun jk => jk.1.1 < jk.2.1 ∧ hit n jk.1 jk.2

private theorem hit_diff_tri (n : ℕ) (i j : Edge n) (hij : i ≠ j)
    (hh : hit n i j) : i.1 ≠ j.1 := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  intro he
  change a=c at he
  subst c
  obtain ⟨p,hp,hb,hd⟩ := hh
  exact sameTriangle_no_common_interior n a b d
    (fun he => hij (Prod.ext rfl he)) p hp hb hd

private theorem insert_pairs (n : ℕ) (s : Finset (Edge n)) (i : Edge n) (hi : i ∉ s) :
    (pairs n (insert i s)).card = (pairs n s).card+(s.filter (hit n i)).card := by
  let other := s.filter (hit n i)
  let embed : Edge n ↪ (Edge n × Edge n) :=
    ⟨fun j => if i.1 < j.1 then (i,j) else (j,i), by
      intro a b h
      change (if i.1 < a.1 then (i,a) else (a,i)) =
        (if i.1 < b.1 then (i,b) else (b,i)) at h
      split_ifs at h <;> simp_all⟩
  have eval (j : Edge n) : embed j = if i.1 < j.1 then (i,j) else (j,i) := rfl
  have hdis : Disjoint (pairs n s) (other.map embed) := by
    rw [Finset.disjoint_left]
    rintro p hp hm
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hm
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
    change (_ ∧ _) at hp
    rw [eval] at hp
    split_ifs at hp <;> exact hi (by tauto)
  have he : pairs n (insert i s) = pairs n s ∪ other.map embed := by
    ext p
    rcases p with ⟨a,b⟩
    constructor
    · intro h
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_insert] at h
      obtain ⟨⟨ha,hb⟩,hlt,hh⟩ := h
      rcases ha with h | ha
      · subst a
        have hb' : b ∈ s := hb.resolve_left (fun h => (lt_irrefl _ (h ▸ hlt)))
        exact mem_union_right _ (mem_map.mpr ⟨b, mem_filter.mpr ⟨hb',hh⟩, by simp [eval,hlt]⟩)
      · rcases hb with h | hb
        · subst b
          exact mem_union_right _ (mem_map.mpr ⟨a, mem_filter.mpr ⟨ha,(hit_symm n a i).mp hh⟩,
            by simp [eval,not_lt_of_ge hlt.le]⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hlt,hh⟩)
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨hab,hcross⟩ := mem_filter.mp h
        obtain ⟨ha,hb⟩ := mem_product.mp hab
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem ha,mem_insert_of_mem hb⟩,hcross⟩
      · obtain ⟨j,hj,h⟩ := mem_map.mp h
        obtain ⟨hjs,hij⟩ := mem_filter.mp hj
        have hn : i ≠ j := fun h => hi (h.symm ▸ hjs)
        have hne := hit_diff_tri n i j hn hij
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · simp [eval,hlt] at h
          obtain ⟨rfl,rfl⟩ := h
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self ..,mem_insert_of_mem hjs⟩,hlt,hij⟩
        · simp [eval,not_lt_of_ge hlt.le] at h
          obtain ⟨rfl,rfl⟩ := h
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem hjs,mem_insert_self ..⟩,hlt,
            (hit_symm n _ _).mp hij⟩
  rw [he, card_union_of_disjoint hdis, card_map]

theorem patterns_card (n : ℕ) (hs : OnlySimpleIntersections n) (s : Finset (Edge n)) :
    (patterns openTri s (side n)).card = 1+s.card+(pairs n s).card := by
  have hp : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hne : openTri.Nonempty := by
    refine ⟨(1/2,Real.sqrt 3/4), ?_⟩
    change 0 < Real.sqrt 3/4 ∧ Real.sqrt 3/4 < Real.sqrt 3*(1/2) ∧
      Real.sqrt 3/4 < Real.sqrt 3*(1-1/2)
    constructor
    · positivity
    · constructor <;> linarith
  induction s using Finset.induction_on with
  | empty => simp [pairs, patterns_empty_indices _ _ hne]
  | @insert i s hi ih =>
    rw [insert_card n hs s i hi, insert_pairs n s i hi, ih, card_insert_of_notMem hi]
    omega

end Team4.Assembly

namespace Team4.Assembly
open OMA.S_oeis_a356984 Team4.Canonical Team5.Insertion Finset
open scoped Classical

private theorem edge_ne_add_two (i : Fin 3) : i ≠ i+2 := by
  fin_cases i <;> decide

private theorem full_pairs_card (n : ℕ) :
    (pairs n (univ : Finset (Edge n))).card = 6 * n.choose 2 := by
  let ordered : Finset (Fin n × Fin n) :=
    (univ ×ˢ univ).filter fun p => p.1 < p.2
  let target := ordered ×ˢ (univ : Finset (Fin 3 × Bool))
  have ho : ∀ j k, (j,k) ∈ ordered ↔ j < k := by
    intro j k
    simp [ordered]
  let forward (p : Edge n × Edge n) : (Fin n × Fin n) × (Fin 3 × Bool) :=
    ((p.1.1,p.2.1),p.1.2,decide (p.2.2 ≠ p.1.2))
  let back (v : (Fin n × Fin n) × (Fin 3 × Bool)) : Edge n × Edge n :=
    ((v.1.1,v.2.1),(v.1.2,if v.2.2 then v.2.1+2 else v.2.1))
  have hEq : (pairs n (univ : Finset (Edge n))).card = target.card := by
    apply Finset.card_bij' (fun p _ => forward p) (fun v _ => back v)
    · rintro ⟨⟨j,i⟩,⟨k,l⟩⟩ hp
      have h : j < k := (mem_filter.mp hp).2.1
      exact mem_product.mpr ⟨(ho j k).mpr h,mem_univ _⟩
    · rintro ⟨⟨j,k⟩,⟨i,b⟩⟩ hv
      have h := (ho j k).mp (mem_product.mp hv).1
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h,?_⟩
      apply (crosses_iff n j k h i _).mpr
      cases b <;> simp
    · rintro ⟨⟨j,i⟩,⟨k,l⟩⟩ hp
      have h := (mem_filter.mp hp).2
      rcases (crosses_iff n j k h.1 i l).mp h.2 with hl | hl
      · subst l
        simp [forward,back]
      · subst l
        simp [forward,back,(edge_ne_add_two i).symm]
    · rintro ⟨⟨j,k⟩,⟨i,b⟩⟩ _
      cases b <;> simp [forward,back,(edge_ne_add_two i).symm]
  have hordered : ordered.card = n.choose 2 := by
    simpa only [ordered, card_univ, Fintype.card_fin] using
      (Finset.card_product_filter_lt (s := (univ : Finset (Fin n))))
  rw [hEq, show target.card = ordered.card * (univ : Finset (Fin 3 × Bool)).card from card_product _ _,
    hordered, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

private theorem six_choose (n : ℕ) : 1 + 3*n + 6*n.choose 2 = 3*n^2+1 := by
  have ht : 2 * n.choose 2 = n*(n-1) := by
    cases n with
    | zero => decide
    | succ n =>
      rw [Nat.choose_two_right]
      have hEven : (n.succ * (n.succ-1)) % 2 = 0 := by
        rw [Nat.mul_mod]
        have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases h with h | h
        · have hz : (n.succ-1)%2 = 0 := by omega
          rw [hz, mul_zero]; decide
        · have hz : n.succ%2 = 0 := by omega
          rw [hz, zero_mul]; decide
      have hdiv := Nat.mod_add_div (n.succ * (n.succ-1)) 2
      rw [hEven, zero_add] at hdiv
      exact hdiv
  cases n with
  | zero => decide
  | succ n =>
    simp only [Nat.succ_sub_one] at ht
    grind

theorem canonical_regions (n : ℕ) (hs : OnlySimpleIntersections n) :
    regionCount n = 3*n^2+1 := by
  have he : {x : ℝ × ℝ | x ∈ openTri ∧ Avoids (univ : Finset (Edge n)) (side n) x} =
      complement n := by
    rw [complement_eq_signDomain]
    ext x
    simp [Avoids]
  have h := card_components_eq_patterns openTri (univ : Finset (Edge n)) (side n)
    openTri_convex (side_continuous n) (side_affine n)
  change Nat.card (ConnectedComponents {x : ℝ × ℝ | x ∈ openTri ∧
    Avoids (univ : Finset (Edge n)) (side n) x}) = _ at h
  rw [he] at h
  rw [regionCount, h, patterns_card n hs, full_pairs_card, card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.mul_comm n 3, six_choose]

theorem exactA356984 : type_of% @OMA.S_oeis_a356984.main :=
  ⟨canonical_regions, Team4.exactTriple⟩

end Team4.Assembly

theorem OMA.solution : type_of% @OMA.S_oeis_a356984.main :=
  Team4.Assembly.exactA356984
