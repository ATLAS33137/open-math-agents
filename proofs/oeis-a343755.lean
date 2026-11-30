import OMAStatements.S_oeis_a343755
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/- Sign cells by Team 4. Affine arrangement, exterior count, and boundary labels
by Team 5. Exact line inventory and assembly by Team 3. -/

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

/-- A component of a finite affine complement is exactly its realized sign cell. -/
theorem component_eq_pattern (U : Set E) (s : Finset ι) (f : ι → E → ℝ)
    (hU : Convex ℝ U) (hc : ∀ i, Continuous (f i)) (hf : ∀ i, AffineLaw (f i))
    (x : E) (hx : x ∈ U ∧ Avoids s f x) :
    connectedComponentIn {z : E | z ∈ U ∧ Avoids s f z} x =
      {z : E | z ∈ U ∧ Avoids s f z ∧ positiveIndices s f z = positiveIndices s f x} := by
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

  rw [hcomp (⟨x,hx⟩ : W)]
  ext z
  exact and_congr_right (fun _ => mem_sameSigns s f x z hx.2)

/-- The sign-pattern count is the cardinality of the connected components
of the actual open complement, without changing the topology or the count. -/
theorem card_components_eq_patterns (U : Set E) (s : Finset ι) (f : ι → E → ℝ)
    (hU : Convex ℝ U) (hc : ∀ i, Continuous (f i)) (hf : ∀ i, AffineLaw (f i)) :
    Nat.card (ConnectedComponents {x : E // x ∈ U ∧ Avoids s f x}) =
      (patterns U s f).card := by
  classical
  let W : Set E := {x | x ∈ U ∧ Avoids s f x}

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
    rw [hmem, component_eq_pattern U s f hU hc hf y.1 y.2]
    change (x.1 ∈ U ∧ Avoids s f x.1 ∧ _) ↔ _
    simp only [x.2.1, x.2.2, true_and]
    constructor
    · intro h
      apply Subtype.ext
      exact h
    · intro h
      exact congrArg (fun p : P => p.val) h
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
  change Nat.card (ConnectedComponents W) = _
  calc
    Nat.card (ConnectedComponents W) = Nat.card P := Nat.card_congr (Equiv.ofBijective lift bij)
    _ = (patterns U s f).card := by simp [P, Nat.card_eq_fintype_card]

end Components

private theorem ordered_hits_insert (s : Finset ι) (i : ι) (hi : i ∉ s)
    (R : ι → ι → Prop) (hsym : ∀ ⦃a b⦄, R a b → R b a) :
    (((insert i s).offDiag).filter (fun p => R p.1 p.2)).card =
      (s.offDiag.filter (fun p => R p.1 p.2)).card + 2 * (s.filter (R i)).card := by
  classical
  let p : ι × ι → Prop := fun q => R q.1 q.2
  let A := s.offDiag.filter p
  let B := ({i} : Finset ι) ×ˢ s.filter (R i)
  let C := s.filter (R i) ×ˢ ({i} : Finset ι)
  have hB : ((({i} : Finset ι) ×ˢ s).filter p) = B := by
    ext q
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, p]
    constructor
    · rintro ⟨⟨h,hq⟩,hr⟩
      exact ⟨h,hq,h ▸ hr⟩
    · rintro ⟨h,hq,hr⟩
      exact ⟨⟨h,hq⟩,h.symm ▸ hr⟩
  have hC : ((s ×ˢ ({i} : Finset ι)).filter p) = C := by
    ext q
    simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, p]
    constructor
    · rintro ⟨⟨hq,h⟩,hr⟩
      exact ⟨⟨hq,h ▸ hsym hr⟩,h⟩
    · rintro ⟨⟨hq,hr⟩,h⟩
      exact ⟨⟨hq,h⟩,h.symm ▸ hsym hr⟩
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    simp only [A, B, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product,
      Finset.mem_singleton] at hq hq'
    exact hi (hq'.1 ▸ hq.1.1)
  have dAC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    simp only [A, C, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product,
      Finset.mem_singleton] at hq hq'
    exact hi (hq'.2 ▸ hq.1.2.1)
  have dBC : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    simp only [B, C, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hq hq'
    exact hi (hq.1 ▸ hq'.1.1)
  change (((insert i s).offDiag).filter p).card = A.card + 2 * (s.filter (R i)).card
  rw [Finset.offDiag_insert hi, Finset.filter_union, Finset.filter_union, hB, hC]
  change ((A ∪ B) ∪ C).card = _
  have dABC : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro q hq hqc
    exact (Finset.mem_union.mp hq).elim (fun h => Finset.disjoint_left.mp dAC h hqc)
      (fun h => Finset.disjoint_left.mp dBC h hqc)
  rw [Finset.card_union_of_disjoint dABC, Finset.card_union_of_disjoint dAB]
  simp only [B, C, Finset.card_product, Finset.card_singleton, one_mul, mul_one]
  omega

section Total

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Region count for a finite simple arrangement. The rightmost term counts
ordered intersecting pairs, so the formula needs no division. -/
theorem twice_card_patterns_simple (U : Set E) (s : Finset ι) (f : ι → E → ℝ)
    (hU : Convex ℝ U) (hUne : U.Nonempty)
    (hc : ∀ j, Continuous (f j)) (hf : ∀ j, AffineLaw (f j))
    (hcross : ∀ i ∈ s, Crosses U (f i))
    (htrace : ∀ i ∈ s, (U ∩ zeroSet (f i)).Nonempty)
    (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Crosses (U ∩ zeroSet (f i)) (f j))
    (hunique : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (U ∩ zeroSet (f i) ∩ zeroSet (f j)).Subsingleton)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      ∀ x ∈ U ∩ zeroSet (f i), f j x = 0 → f k x ≠ 0) :
    2 * (patterns U s f).card = 2 + 2 * s.card +
      (s.offDiag.filter fun p => (U ∩ zeroSet (f p.1) ∩ zeroSet (f p.2)).Nonempty).card := by
  classical
  let R (i j : ι) := (U ∩ zeroSet (f i) ∩ zeroSet (f j)).Nonempty
  have hs : ∀ ⦃a b⦄, R a b → R b a := by
    rintro i j ⟨x,⟨⟨hu,hi⟩,hj⟩⟩
    exact ⟨x,⟨⟨hu,hj⟩,hi⟩⟩
  induction s using Finset.induction_on with
  | empty => simp [patterns_empty_indices U f hUne]
  | @insert i s hi ih =>
    have he (j : ι) (hj : j ∈ s) : i ≠ j := fun h => hi (h.symm ▸ hj)
    have hinj (j : ι) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hmi := Finset.mem_insert_self i s
    have step := card_patterns_insert_of_simple U s f i hi hU hc hf
      (hcross _ hmi) (hU.inter (convex_zeroSet _ (hf i))) (htrace _ hmi)
      (fun j hj => hx _ hmi _ (hinj _ hj) (he _ hj))
      (fun j hj => hunique _ hmi _ (hinj _ hj) (he _ hj))
      (fun j hj k hk hn => hdist _ hmi _ (hinj _ hj) _ (hinj _ hk) (he _ hj) (he _ hk) hn)
    have old := ih (fun j hj => hcross _ (hinj _ hj)) (fun j hj => htrace _ (hinj _ hj))
      (fun j hj k hk => hx _ (hinj _ hj) _ (hinj _ hk))
      (fun j hj k hk => hunique _ (hinj _ hj) _ (hinj _ hk))
      (fun j hj k hk l hl => hdist _ (hinj _ hj) _ (hinj _ hk) _ (hinj _ hl))
    change 2 * _ = 2 + 2 * (insert i s).card +
      ((insert i s).offDiag.filter (fun p => R p.1 p.2)).card
    rw [step, Finset.card_insert_of_notMem hi, ordered_hits_insert s i hi R hs]
    change _ = 2 + 2 * _ +
      ((s.offDiag.filter fun p => (U ∩ zeroSet (f p.1) ∩ zeroSet (f p.2)).Nonempty).card +
      2 * (s.filter fun j => (U ∩ zeroSet (f i) ∩ zeroSet (f j)).Nonempty).card)
    omega

end Total

end Team5.Insertion

namespace Team5.Exterior

open Set Finset Team5.Insertion
open scoped Classical

variable {ι : Type*} [DecidableEq ι]

abbrev Point := ℝ × ℝ

def height (m b : ι → ℝ) (i : ι) (x : ℝ) := m i * x + b i

def side (m b : ι → ℝ) (i : ι) (p : Point) := p.2 - height m b i p.1

def cell (s p : Finset ι) (m b : ι → ℝ) : Set Point :=
  {x | Avoids s (side m b) x ∧ positiveIndices s (side m b) x = p}

theorem mem_cell {s p : Finset ι} {m b : ι → ℝ} {x : Point} (hp : p ⊆ s) :
    x ∈ cell s p m b ↔
      (∀ i ∈ p, height m b i x.1 < x.2) ∧
      (∀ j ∈ s \ p, x.2 < height m b j x.1) := by
  classical
  constructor
  · rintro ⟨hn, he⟩
    constructor
    · intro i hi
      have h : i ∈ positiveIndices s (side m b) x := he.symm ▸ hi
      exact sub_pos.mp (Finset.mem_filter.mp h).2
    · intro j hj
      obtain ⟨hjs,hjp⟩ := Finset.mem_sdiff.mp hj
      have h := hn j hjs
      have hn' : ¬ 0 < side m b j x := fun hpos =>
        hjp (he ▸ Finset.mem_filter.mpr ⟨hjs,hpos⟩)
      change x.2 - height m b j x.1 ≠ 0 at h
      change ¬ 0 < x.2 - height m b j x.1 at hn'
      exact sub_neg.mp (lt_of_le_of_ne (le_of_not_gt hn') h)
  · rintro ⟨hl,hu⟩
    constructor
    · intro i hi
      by_cases h : i ∈ p
      · exact ne_of_gt (sub_pos.mpr (hl i h))
      · exact ne_of_lt (sub_neg.mpr (hu i (Finset.mem_sdiff.mpr ⟨hi,h⟩)))
    · ext i
      simp only [positiveIndices, Finset.mem_filter]
      constructor
      · rintro ⟨hi,hh⟩
        by_contra h
        exact (not_lt_of_ge (hu i (Finset.mem_sdiff.mpr ⟨hi,h⟩)).le) (sub_pos.mp hh)
      · intro hi
        exact ⟨hp hi,sub_pos.mpr (hl i hi)⟩

theorem slice_feasible (s p : Finset ι) (m b : ι → ℝ) (x : ℝ) (hp : p ⊆ s) :
    (∃ y : ℝ, (x,y) ∈ cell s p m b) ↔
      ∀ i ∈ p, ∀ j ∈ s \ p, height m b i x < height m b j x := by
  classical
  constructor
  · rintro ⟨y,hy⟩ i hi j hj
    obtain ⟨hl,hu⟩ := mem_cell hp |>.mp hy
    exact (hl i hi).trans (hu j hj)
  · intro h
    by_cases hl : p.Nonempty
    · obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image p (fun i => height m b i x) hl
      by_cases hu : (s \ p).Nonempty
      · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (s \ p) (fun j => height m b j x) hu
        obtain ⟨y,hy₁,hy₂⟩ := exists_between (h _ hi _ hj)
        exact ⟨y,mem_cell hp |>.mpr ⟨fun k hk => (hmax _ hk).trans_lt hy₁,
          fun k hk => hy₂.trans_le (hmin _ hk)⟩⟩
      · exact ⟨height m b i x + 1,mem_cell hp |>.mpr
          ⟨fun k hk => (hmax _ hk).trans_lt (by linarith),
           fun k hk => (hu ⟨k,hk⟩).elim⟩⟩
    · by_cases hu : (s \ p).Nonempty
      · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (s \ p) (fun j => height m b j x) hu
        exact ⟨height m b j x - 1,mem_cell hp |>.mpr
          ⟨fun k hk => (hl ⟨k,hk⟩).elim,
           fun k hk => (by linarith : height m b j x - 1 < height m b j x).trans_le (hmin _ hk)⟩⟩
      · exact ⟨0,mem_cell hp |>.mpr
          ⟨fun k hk => (hl ⟨k,hk⟩).elim,fun k hk => (hu ⟨k,hk⟩).elim⟩⟩

private noncomputable def slice (s : Finset ι) (m b : ι → ℝ) (x : ℝ) : Finset (Finset ι) :=
  patterns Set.univ s (fun i y => y - height m b i x)

omit [DecidableEq ι] in
private theorem mem_slice {s p : Finset ι} {m b : ι → ℝ} {x : ℝ} :
    p ∈ slice s m b x ↔ ∃ y : ℝ, (x,y) ∈ cell s p m b := by
  rw [slice,mem_patterns]
  constructor
  · rintro ⟨y,_,hy,he⟩
    exact ⟨y,hy,he.symm⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨y,Set.mem_univ _,hy,he.symm⟩

private theorem card_slice (s : Finset ι) (m b : ι → ℝ) (x : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → height m b i x ≠ height m b j x) :
    (slice s m b x).card = 1 + s.card := by
  classical
  let f (i : ι) (y : ℝ) := y - height m b i x
  have ha (i : ι) : AffineLaw (f i) := by
    intro a b t
    simp only [f, along, smul_eq_mul]
    ring
  have hzero (i : ι) (y : ℝ) : f i y = 0 ↔ y = height m b i x := sub_eq_zero
  have hcross (i : ι) : Crosses (Set.univ : Set ℝ) (f i) := by
    have hh := crosses_open_inter (Set.univ : Set ℝ) Set.univ isOpen_univ
      (fun _ _ _ _ _ => Set.mem_univ _) (f i) (ha i)
      ⟨height m b i x + 1,Set.mem_univ _,by simp [f]⟩
    simpa only [Set.univ_inter] using hh
  have hz : s.filter (fun i => (Set.univ ∩ zeroSet (f i)).Nonempty) = s := by
    apply Finset.filter_true_of_mem
    intro i _
    exact ⟨height m b i x,Set.mem_univ _,sub_self _⟩
  change (patterns Set.univ s f).card = _
  rw [card_trace_patterns Set.univ s f convex_univ Set.univ_nonempty
    (fun i => continuous_id.sub continuous_const) ha (fun i _ => hcross i) ?_ ?_,hz]
  · intro i _ p hp q hq
    exact ((hzero i p).mp hp.2).trans ((hzero i q).mp hq.2).symm
  · intro i hi j hj hne y _ hy hy'
    exact h i hi j hj hne (((hzero i y).mp hy).symm.trans ((hzero j y).mp hy'))

private noncomputable def crossingX (m b : ι → ℝ) (i j : ι) : ℝ := (b j - b i) / (m i - m j)

private noncomputable def sweepBound (s : Finset ι) (m b : ι → ℝ) : ℝ :=
  1 + ∑ ij ∈ s ×ˢ s, |crossingX m b ij.1 ij.2|

omit [DecidableEq ι] in
private theorem crossingX_lt_bound (s : Finset ι) (m b : ι → ℝ)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    |crossingX m b i j| < sweepBound s m b := by
  have h := Finset.single_le_sum
    (s := s ×ˢ s) (f := fun ij => |crossingX m b ij.1 ij.2|)
    (fun _ _ => abs_nonneg _) (show (i,j) ∈ s ×ˢ s from Finset.mem_product.mpr ⟨hi,hj⟩)
  unfold sweepBound
  linarith

omit [DecidableEq ι] in
private theorem bound_pos (s : Finset ι) (m b : ι → ℝ) : 0 < sweepBound s m b := by
  unfold sweepBound
  have hh : 0 ≤ ∑ ij ∈ s ×ˢ s, |crossingX m b ij.1 ij.2| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  linarith

omit [DecidableEq ι] in
private theorem height_diff (m b : ι → ℝ) {i j : ι} (h : m i ≠ m j) (x : ℝ) :
    height m b i x - height m b j x = (m i - m j) * (x - crossingX m b i j) := by
  have hq : (m i - m j) * crossingX m b i j = b j - b i := by
    unfold crossingX
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr h)
  unfold height
  rw [mul_sub, hq]
  ring

omit [DecidableEq ι] in
private theorem right_comparison (s : Finset ι) (m b : ι → ℝ)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) {x : ℝ} (hx : sweepBound s m b ≤ x) :
    height m b i x < height m b j x ↔ m i < m j ∨ (m i = m j ∧ b i < b j) := by
  by_cases he : m i = m j
  · simp only [he, lt_self_iff_false, true_and, false_or, height, add_lt_add_iff_left]
  · have hp : 0 < x - crossingX m b i j := sub_pos.mpr
      (((le_abs_self _).trans_lt (crossingX_lt_bound s m b hi hj)).trans_le hx)
    rw [← sub_neg, height_diff m b he, mul_neg_iff]
    simp [he, hp, not_lt_of_ge hp.le, sub_neg]

omit [DecidableEq ι] in
private theorem left_comparison (s : Finset ι) (m b : ι → ℝ)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) {x : ℝ} (hx : x ≤ -sweepBound s m b) :
    height m b i x < height m b j x ↔ m j < m i ∨ (m i = m j ∧ b i < b j) := by
  by_cases he : m i = m j
  · simp only [he, lt_self_iff_false, true_and, false_or, height, add_lt_add_iff_left]
  · have hp : x - crossingX m b i j < 0 := by
      have hcross := crossingX_lt_bound s m b hi hj
      have hneg := neg_abs_le (crossingX m b i j)
      linarith
    rw [← sub_neg, height_diff m b he, mul_neg_iff]
    simp [he, hp, not_lt_of_ge hp.le, sub_pos]

private theorem hits_right (s p : Finset ι) (m b : ι → ℝ) (hp : p ⊆ s)
    {x : ℝ} (hx : sweepBound s m b ≤ x) :
    (∃ y : ℝ, (x,y) ∈ cell s p m b) ↔ p ∈ slice s m b (sweepBound s m b) := by
  rw [mem_slice, slice_feasible s p m b x hp, slice_feasible s p m b _ hp]
  constructor <;> intro h i hi j hj
  · exact (right_comparison s m b (hp hi) (Finset.mem_sdiff.mp hj).1 le_rfl).mpr
      ((right_comparison s m b (hp hi) (Finset.mem_sdiff.mp hj).1 hx).mp (h i hi j hj))
  · exact (right_comparison s m b (hp hi) (Finset.mem_sdiff.mp hj).1 hx).mpr
      ((right_comparison s m b (hp hi) (Finset.mem_sdiff.mp hj).1 le_rfl).mp (h i hi j hj))

private theorem hits_left (s p : Finset ι) (m b : ι → ℝ) (hp : p ⊆ s)
    {x : ℝ} (hx : x ≤ -sweepBound s m b) :
    (∃ y : ℝ, (x,y) ∈ cell s p m b) ↔ p ∈ slice s m b (-sweepBound s m b) := by
  rw [mem_slice, slice_feasible s p m b x hp, slice_feasible s p m b _ hp]
  constructor <;> intro h i hi j hj
  · exact (left_comparison s m b (hp hi) (Finset.mem_sdiff.mp hj).1 le_rfl).mpr
      ((left_comparison s m b (hp hi) (Finset.mem_sdiff.mp hj).1 hx).mp (h i hi j hj))
  · exact (left_comparison s m b (hp hi) (Finset.mem_sdiff.mp hj).1 hx).mpr
      ((left_comparison s m b (hp hi) (Finset.mem_sdiff.mp hj).1 le_rfl).mp (h i hi j hj))

private theorem endpoints_mem (s : Finset ι) (m b : ι → ℝ) (x : ℝ) :
    ∅ ∈ slice s m b x ∧ s ∈ slice s m b x := by
  simp only [mem_slice, slice_feasible s ∅ m b x (Finset.empty_subset _),
    slice_feasible s s m b x (Finset.Subset.refl _), Finset.sdiff_self,
    Finset.notMem_empty, false_implies, implies_true, and_self]

/-- A mixed sign pattern appearing at both extremes would force every slope equal. -/
private theorem slices_inter (s : Finset ι) (m b : ι → ℝ)
    (hn : ∃ i ∈ s, ∃ j ∈ s, m i ≠ m j) :
    slice s m b (-sweepBound s m b) ∩ slice s m b (sweepBound s m b) = {∅,s} := by
  classical
  ext p
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hl,hr⟩
    have hs : p ⊆ s := pattern_subset hl
    by_contra! h
    have hpos : p.Nonempty := h.1
    have hneg : (s \ p).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      exact fun hsub => h.2 (Finset.Subset.antisymm hs hsub)
    have he (i : ι) (hi : i ∈ p) (j : ι) (hj : j ∈ s \ p) : m i = m j := by
      have hh := (Finset.mem_sdiff.mp hj).1
      have hc₁ := (slice_feasible s p m b _ hs).mp (mem_slice.mp hl) i hi j hj
      have hc₂ := (slice_feasible s p m b _ hs).mp (mem_slice.mp hr) i hi j hj
      rcases (left_comparison s m b (hs hi) hh le_rfl).mp hc₁ with hlt | hEq
      · rcases (right_comparison s m b (hs hi) hh le_rfl).mp hc₂ with hlt' | hEq
        · exact (lt_asymm hlt hlt').elim
        · exact hEq.1
      · exact hEq.1
    obtain ⟨a,ha⟩ := hpos
    obtain ⟨d,hd⟩ := hneg
    have hall (i : ι) (hi : i ∈ s) : m i = m a := by
      by_cases hp : i ∈ p
      · exact (he i hp d hd).trans (he a ha d hd).symm
      · exact (he a ha i (Finset.mem_sdiff.mpr ⟨hi,hp⟩)).symm
    obtain ⟨i,hi,j,hj,hij⟩ := hn
    exact hij ((hall i hi).trans (hall j hj).symm)
  · rintro (he | he)
    · subst p
      exact ⟨(endpoints_mem s m b _).1,(endpoints_mem s m b _).1⟩
    · subst p
      exact ⟨(endpoints_mem s m b _).2,(endpoints_mem s m b _).2⟩

private theorem bounded_iff (W : Set Point) :
    Bornology.IsBounded W ↔ ∃ r : ℝ, ∀ x ∈ W, |x.1| < r ∧ |x.2| < r := by
  rw [Metric.isBounded_iff_subset_ball ((0,0) : Point)]
  simp only [Set.subset_def, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]

omit [DecidableEq ι] in
private theorem height_abs_bound (m b : ι → ℝ) (i : ι) {x M : ℝ} (hx : |x| ≤ M) :
    |height m b i x| ≤ |m i| * M + |b i| := by
  unfold height
  calc
    |m i * x + b i| ≤ |m i * x| + |b i| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul]; gcongr

private theorem far_cell (s p : Finset ι) (m b : ι → ℝ) (hp : p ⊆ s) :
    ¬ Bornology.IsBounded (cell s p m b) ↔
      p ∈ slice s m b (-sweepBound s m b) ∪ slice s m b (sweepBound s m b) := by
  classical
  let M := sweepBound s m b
  rw [Finset.mem_union]
  constructor
  · contrapose!
    rintro ⟨hl,hr⟩
    have hne : p.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun he =>
      hl (he.symm ▸ (endpoints_mem s m b _).1))
    have hns : (s \ p).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      exact fun hsub => hl ((Finset.Subset.antisymm hp hsub).symm ▸ (endpoints_mem s m b _).2)
    obtain ⟨i,hi⟩ := hne
    obtain ⟨j,hj⟩ := hns
    let A := |m i| * M + |b i|
    let B := |m j| * M + |b j|
    apply (bounded_iff _).mpr
    refine ⟨M + A + B + 1, ?_⟩
    intro x hx
    have hL : -M < x.1 := by
      by_contra! he
      exact hl ((hits_left s p m b hp he).mp ⟨x.2,hx⟩)
    have hR : x.1 < M := by
      by_contra! he
      exact hr ((hits_right s p m b hp he).mp ⟨x.2,hx⟩)
    have hM : |x.1| < M := abs_lt.mpr ⟨hL,hR⟩
    have hA : 0 ≤ A := add_nonneg (mul_nonneg (abs_nonneg _) (bound_pos s m b).le) (abs_nonneg _)
    have hB : 0 ≤ B := add_nonneg (mul_nonneg (abs_nonneg _) (bound_pos s m b).le) (abs_nonneg _)
    refine ⟨by linarith, abs_lt.mpr ⟨?_,?_⟩⟩
    · have h := height_abs_bound m b i hM.le
      have hlow := (mem_cell hp).mp hx |>.1 i hi
      have hab := neg_abs_le (height m b i x.1)
      change |height m b i x.1| ≤ A at h
      linarith
    · have h := height_abs_bound m b j hM.le
      have hhigh := (mem_cell hp).mp hx |>.2 j hj
      have hab := le_abs_self (height m b j x.1)
      change |height m b j x.1| ≤ B at h
      linarith
  · intro hor hb
    obtain ⟨r,hr⟩ := (bounded_iff _).mp hb
    let T := max r M + 1
    have hT : M ≤ T := (le_max_right r M).trans (by dsimp [T]; linarith)
    have hrT : r < T := (le_max_left r M).trans_lt (by dsimp [T]; linarith)
    rcases hor with h | h
    · have hneg : -T ≤ -sweepBound s m b := neg_le_neg hT
      obtain ⟨y,hy⟩ := (hits_left s p m b hp hneg).mpr h
      have hh := (hr (-T,y) hy).1
      simp only [abs_neg] at hh
      exact (not_lt_of_ge (hrT.le.trans (le_abs_self T))) hh
    · obtain ⟨y,hy⟩ := (hits_right s p m b hp hT).mpr h
      exact (not_lt_of_ge (hrT.le.trans (le_abs_self T))) (hr (T,y) hy).1

private noncomputable def exteriorPatterns (s : Finset ι) (m b : ι → ℝ) : Finset (Finset ι) :=
  (patterns Set.univ s (side m b)).filter fun p => ¬ Bornology.IsBounded (cell s p m b)

private theorem exteriorPatterns_eq (s : Finset ι) (m b : ι → ℝ) :
    exteriorPatterns s m b =
      slice s m b (-sweepBound s m b) ∪ slice s m b (sweepBound s m b) := by
  classical
  ext p
  rw [exteriorPatterns, Finset.mem_filter]
  constructor
  · intro h
    exact (far_cell s p m b (pattern_subset h.1)).mp h.2
  · intro h
    have hp : p ⊆ s := (Finset.mem_union.mp h).elim pattern_subset pattern_subset
    refine ⟨?_,(far_cell s p m b hp).mpr h⟩
    apply mem_patterns.mpr
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨y,hy,he⟩ := mem_slice.mp h
      exact ⟨(_,y),Set.mem_univ _,hy,he.symm⟩
    · obtain ⟨y,hy,he⟩ := mem_slice.mp h
      exact ⟨(_,y),Set.mem_univ _,hy,he.symm⟩

omit [DecidableEq ι] in
private theorem slices_distinct (s : Finset ι) (m b : ι → ℝ)
    (hinj : Set.InjOn (fun i => (m i,b i)) (↑s : Set ι)) :
    let M := sweepBound s m b
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → height m b i M ≠ height m b j M) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → height m b i (-M) ≠ height m b j (-M)) := by
  intro M
  have compare (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
      (m i < m j ∨ m j < m i) ∨
        (m i = m j ∧ (b i < b j ∨ b j < b i)) := by
    rcases lt_trichotomy (m i) (m j) with h | h | h
    · exact Or.inl (Or.inl h)
    · refine Or.inr ⟨h,?_⟩
      apply lt_or_gt_of_ne
      intro he
      exact hne (hinj hi hj (Prod.ext h he))
    · exact Or.inl (Or.inr h)
  constructor
  · intro i hi j hj hne
    rcases compare i j hi hj hne with (h | h) | ⟨he,h | h⟩
    · exact ne_of_lt ((right_comparison s m b hi hj le_rfl).mpr (Or.inl h))
    · exact ne_of_gt ((right_comparison s m b hj hi le_rfl).mpr (Or.inl h))
    · exact ne_of_lt ((right_comparison s m b hi hj le_rfl).mpr (Or.inr ⟨he,h⟩))
    · exact ne_of_gt ((right_comparison s m b hj hi le_rfl).mpr (Or.inr ⟨he.symm,h⟩))
  · intro i hi j hj hne
    rcases compare i j hi hj hne with (h | h) | ⟨he,h | h⟩
    · exact ne_of_gt ((left_comparison s m b hj hi le_rfl).mpr (Or.inl h))
    · exact ne_of_lt ((left_comparison s m b hi hj le_rfl).mpr (Or.inl h))
    · exact ne_of_lt ((left_comparison s m b hi hj le_rfl).mpr (Or.inr ⟨he,h⟩))
    · exact ne_of_gt ((left_comparison s m b hj hi le_rfl).mpr (Or.inr ⟨he.symm,h⟩))

theorem exteriorPatterns_card (s : Finset ι) (m b : ι → ℝ)
    (hinj : Set.InjOn (fun i => (m i,b i)) (↑s : Set ι))
    (hn : ∃ i ∈ s, ∃ j ∈ s, m i ≠ m j) :
    (exteriorPatterns s m b).card = 2 * s.card := by
  classical
  have hbound := slices_distinct s m b hinj
  have hleft := card_slice s m b (-sweepBound s m b) hbound.2
  have hright := card_slice s m b (sweepBound s m b) hbound.1
  have hinter := slices_inter s m b hn
  have hp : (({∅,s} : Finset (Finset ι))).card = 2 := by
    obtain ⟨i,hi,_,_,_⟩ := hn
    have hs : (∅ : Finset ι) ≠ s := fun h => (Finset.notMem_empty i) (h.symm ▸ hi)
    simp [Finset.card_insert_of_notMem,hs]
  have hc := Finset.card_union_add_card_inter (slice s m b (-sweepBound s m b))
    (slice s m b (sweepBound s m b))
  rw [hinter,hp,hleft,hright] at hc
  rw [exteriorPatterns_eq]
  omega

/-- The exact plane complement of the graph lines in s. -/
def complement (s : Finset ι) (m b : ι → ℝ) : Set Point :=
  {x | Avoids s (side m b) x}

def regions (s : Finset ι) (m b : ι → ℝ) : Set (Set Point) :=
  {C | ∃ x ∈ complement s m b, C = connectedComponentIn (complement s m b) x}

omit [DecidableEq ι] in
private theorem side_affine (m b : ι → ℝ) (i : ι) : AffineLaw (side m b i) := by
  intro a d t
  simp only [side,height,along,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  ring

omit [DecidableEq ι] in
private theorem side_continuous (m b : ι → ℝ) (i : ι) : Continuous (side m b i) :=
  continuous_snd.sub ((continuous_const.mul continuous_fst).add continuous_const)

private theorem component_eq_cell (s : Finset ι) (m b : ι → ℝ) (x : Point)
    (hx : x ∈ complement s m b) :
    connectedComponentIn (complement s m b) x =
      cell s (positiveIndices s (side m b) x) m b := by
  have h := component_eq_pattern Set.univ s (side m b) convex_univ
    (side_continuous m b) (side_affine m b) x ⟨Set.mem_univ _,hx⟩
  simpa only [Set.mem_univ, true_and, complement, cell] using h

private theorem regions_eq_images (s : Finset ι) (m b : ι → ℝ) :
    regions s m b = (fun p => cell s p m b) '' ↑(patterns Set.univ s (side m b)) := by
  ext C
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨positiveIndices s (side m b) x,?_,(component_eq_cell s m b x hx).symm⟩
    exact mem_patterns.mpr ⟨x,Set.mem_univ _,hx,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨x,_,hx,rfl⟩ := mem_patterns.mp hp
    exact ⟨x,hx,(component_eq_cell s m b x hx).symm⟩

omit [DecidableEq ι] in
private theorem cell_injective (s : Finset ι) (m b : ι → ℝ) :
    Set.InjOn (fun p => cell s p m b) (↑(patterns Set.univ s (side m b))) := by
  intro p hp q _ he
  obtain ⟨x,_,hn,hp'⟩ := mem_patterns.mp hp
  have hx : x ∈ cell s p m b := ⟨hn,hp'.symm⟩
  change cell s p m b = cell s q m b at he
  have hy : x ∈ cell s q m b := he ▸ hx
  exact hp'.trans hy.2

private theorem exterior_eq_images (s : Finset ι) (m b : ι → ℝ) :
    {C | C ∈ regions s m b ∧ ¬ Bornology.IsBounded C} =
      (fun p => cell s p m b) '' ↑(exteriorPatterns s m b) := by
  rw [regions_eq_images]
  ext C
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,hb⟩
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,hb⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    have hh := Finset.mem_filter.mp hp
    exact ⟨⟨p,hh.1,rfl⟩,hh.2⟩

private theorem exterior_ncard_eq_patterns (s : Finset ι) (m b : ι → ℝ) :
    {C | C ∈ regions s m b ∧ ¬ Bornology.IsBounded C}.ncard =
      (exteriorPatterns s m b).card := by
  rw [exterior_eq_images, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  exact (cell_injective s m b).mono (fun _ h => (Finset.mem_filter.mp h).1)

/-- Exactly twice as many unbounded complement components as lines, for a finite
family of distinct graph lines with at least two directions. Parallel members
are allowed. A generic linear shear makes any finite planar family nonvertical. -/
theorem exterior_ncard (s : Finset ι) (m b : ι → ℝ)
    (hinj : Set.InjOn (fun i => (m i,b i)) (↑s : Set ι))
    (hn : ∃ i ∈ s, ∃ j ∈ s, m i ≠ m j) :
    {C | C ∈ regions s m b ∧ ¬ Bornology.IsBounded C}.ncard = 2 * s.card := by
  rw [exterior_ncard_eq_patterns, exteriorPatterns_card s m b hinj hn]

/-- The convenience form of the exterior count used by A343755. -/
theorem region_count_difference (s : Finset ι) (m b : ι → ℝ)
    (hinj : Set.InjOn (fun i => (m i,b i)) (↑s : Set ι))
    (hn : ∃ i ∈ s, ∃ j ∈ s, m i ≠ m j) :
    (regions s m b).ncard =
      {C | C ∈ regions s m b ∧ Bornology.IsBounded C}.ncard + 2 * s.card := by
  classical
  let Q := regions s m b
  let B : Set (Set Point) := {C | C ∈ Q ∧ Bornology.IsBounded C}
  have hB : B ⊆ Q := fun _ h => h.1
  have hfin : Q.Finite := by
    dsimp [Q]
    rw [regions_eq_images]
    exact (Finset.finite_toSet _).image _
  have he : Q \ B = {C | C ∈ Q ∧ ¬ Bornology.IsBounded C} := by
    ext C
    simp [B]
  have h := Set.ncard_sdiff_add_ncard_of_subset hB hfin
  change (Q \ B).ncard + B.ncard = Q.ncard at h
  rw [he, exterior_ncard s m b hinj hn] at h
  change Q.ncard = B.ncard + 2 * s.card
  omega

/-- For an all-parallel family the two slices yield the same patterns.
In particular, the two ends of a strip belong to the same component. -/
theorem all_parallel_exterior_ncard (s : Finset ι) (m b : ι → ℝ)
    (hinj : Set.InjOn (fun i => (m i,b i)) (↑s : Set ι))
    (hpar : ∀ i ∈ s, ∀ j ∈ s, m i = m j) :
    {C | C ∈ regions s m b ∧ ¬ Bornology.IsBounded C}.ncard = 1 + s.card := by
  classical
  let M := sweepBound s m b
  have hsame : slice s m b (-M) = slice s m b M := by
    ext p
    have conv (x y : ℝ) (hx : p ∈ slice s m b x) : p ∈ slice s m b y := by
      have hp : p ⊆ s := pattern_subset hx
      have h := (slice_feasible s p m b x hp).mp (mem_slice.mp hx)
      apply mem_slice.mpr ((slice_feasible s p m b y hp).mpr ?_)
      intro i hi j hj
      have he := hpar i (hp hi) j (Finset.mem_sdiff.mp hj).1
      have hxy := h i hi j hj
      simp only [height,he,add_lt_add_iff_left] at hxy ⊢
      exact hxy
    exact ⟨conv _ _,conv _ _⟩
  rw [exterior_ncard_eq_patterns, exteriorPatterns_eq, show slice s m b (-sweepBound s m b) =
    slice s m b (sweepBound s m b) from hsame, Finset.union_self]
  exact card_slice s m b _ (slices_distinct s m b hinj).1


/-- Region sets of an arbitrary planar domain. -/
def components (U : Set Point) : Set (Set Point) :=
  {C | ∃ x ∈ U, C = connectedComponentIn U x}

theorem regions_finite (s : Finset ι) (m b : ι → ℝ) : (regions s m b).Finite := by
  rw [regions_eq_images]
  exact (Finset.finite_toSet _).image _

private theorem component_image (e : Point ≃ₜ Point) (U : Set Point) (x : Point) (hx : x ∈ U) :
    e '' connectedComponentIn U x = connectedComponentIn (e '' U) (e x) := by
  apply Set.Subset.antisymm (e.continuous.continuousOn.image_connectedComponentIn_subset hx)
  have h := e.symm.continuous.continuousOn.image_connectedComponentIn_subset
    (Set.mem_image_of_mem e hx)
  have hU : e.symm '' (e '' U) = U := by
    rw [Set.image_image]
    simp
  intro y hy
  refine ⟨e.symm y,?_,by simp⟩
  have hh := h (Set.mem_image_of_mem e.symm hy)
  simpa only [hU, Homeomorph.symm_apply_apply] using hh

private theorem components_image (e : Point ≃ₜ Point) (U : Set Point) :
    components (e '' U) = (fun C => e '' C) '' components U := by
  ext C
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨connectedComponentIn U x,⟨x,hx,rfl⟩,component_image e U x hx⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨e x,Set.mem_image_of_mem e hx,component_image e U x hx⟩

private theorem count_image (e : Point ≃ₜ Point) (U : Set Point)
    (hb : ∀ C : Set Point, Bornology.IsBounded (e '' C) ↔ Bornology.IsBounded C) :
    (components (e '' U)).ncard = (components U).ncard ∧
    {C | C ∈ components (e '' U) ∧ Bornology.IsBounded C}.ncard =
      {C | C ∈ components U ∧ Bornology.IsBounded C}.ncard := by
  have hinj : Function.Injective (fun C : Set Point => e '' C) :=
    Set.image_injective.mpr e.injective
  have he : {C | C ∈ components (e '' U) ∧ Bornology.IsBounded C} =
      (fun C => e '' C) '' {C | C ∈ components U ∧ Bornology.IsBounded C} := by
    rw [components_image]
    ext C
    constructor
    · rintro ⟨⟨D,hD,rfl⟩,h⟩
      exact ⟨D,⟨hD,(hb D).mp h⟩,rfl⟩
    · rintro ⟨D,⟨hD,hbnd⟩,rfl⟩
      exact ⟨⟨D,hD,rfl⟩,(hb D).mpr hbnd⟩
  rw [he, components_image, hinj.injOn.ncard_image, hinj.injOn.ncard_image]
  exact ⟨rfl,rfl⟩

private def shear (t : ℝ) : Point ≃ₜ Point where
  toFun p := (p.1 + t * p.2, p.2)
  invFun p := (p.1 - t * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := (continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (continuous_const.mul continuous_snd)).prodMk continuous_snd

private theorem shear_bounded (t : ℝ) (U : Set Point) (h : Bornology.IsBounded U) :
    Bornology.IsBounded (shear t '' U) := by
  obtain ⟨r,hr⟩ := (bounded_iff U).mp h
  let R := max r 1
  have hRp : 0 ≤ R := (show (0 : ℝ) ≤ 1 from zero_le_one).trans (le_max_right ..)
  apply (bounded_iff _).mpr
  refine ⟨R + |t| * R + 1, ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨hx,hy⟩ := hr p hp
  change |p.1 + t * p.2| < _ ∧ |p.2| < _
  have hyR : |p.2| ≤ R := hy.le.trans (le_max_left ..)
  have hm : |t| * |p.2| ≤ |t| * R := mul_le_mul_of_nonneg_left hyR (abs_nonneg _)
  have hn := mul_nonneg (abs_nonneg t) hRp
  refine ⟨(abs_add_le _ _).trans_lt ?_,by linarith⟩
  rw [abs_mul]
  have hxR : |p.1| ≤ R := hx.le.trans (le_max_left ..)
  linarith

private theorem shear_bounded_iff (t : ℝ) (U : Set Point) :
    Bornology.IsBounded (shear t '' U) ↔ Bornology.IsBounded U := by
  refine ⟨fun h => ?_,shear_bounded t U⟩
  have hh := shear_bounded (-t) _ h
  rw [Set.image_image] at hh
  have he : (fun p : Point => shear (-t) (shear t p)) = id := by
    funext p
    change (p.1 + t * p.2 + (-t) * p.2, p.2) = p
    ext <;> ring
  rwa [he,Set.image_id] at hh

/-- The line of equation a x + b y = c. -/
def equationLine (a b c : ℝ) : Set Point := {p | a * p.1 + b * p.2 = c}

omit [DecidableEq ι] in
/-- Every finite set of planar line equations admits a shear leaving
a nonzero coefficient on y for all active lines. -/
private theorem exists_good_shear (s : Finset ι) (a b : ι → ℝ)
    (hn : ∀ i ∈ s, a i ≠ 0 ∨ b i ≠ 0) :
    ∃ t : ℝ, ∀ i ∈ s, b i - a i * t ≠ 0 := by
  classical
  let t := 1 + ∑ i ∈ s, |b i / a i|
  refine ⟨t,fun i hi h => ?_⟩
  have ha : a i ≠ 0 := by
    intro hzero
    have hb : b i = 0 := by simpa [hzero] using h
    exact (hn i hi).elim (fun h => h hzero) (fun h => h hb)
  have he : b i / a i = t := (div_eq_iff ha).mpr (by linarith [mul_comm t (a i)])
  have hs := Finset.single_le_sum (f := fun j => |b j / a j|)
    (fun _ _ => abs_nonneg _) hi
  have hle := (le_abs_self (b i / a i)).trans hs
  dsimp [t] at he
  linarith

private theorem shear_line_iff (a b c t : ℝ) (p : Point) (hd : b-a*t ≠ 0) :
    p ∈ equationLine a b c ↔
      (shear t p).2 = (-a / (b-a*t)) * (shear t p).1 + c/(b-a*t) := by
  change a * p.1 + b * p.2 = c ↔ p.2 = (-a / (b-a*t)) * (p.1+t*p.2) + c/(b-a*t)
  have hre : (-a / (b-a*t)) * (p.1+t*p.2) + c/(b-a*t) =
      ((-a) * (p.1+t*p.2) + c)/(b-a*t) := by rw [add_div, div_mul_eq_mul_div]
  rw [hre,eq_div_iff hd]
  constructor <;> intro h <;> linear_combination h

/-- Whole-plane region formula for distinct full line equations. This allows
vertical lines, parallel classes, and multiple intersections. -/
theorem equation_region_count (s : Finset ι) (a b c : ι → ℝ)
    (hn : ∀ i ∈ s, a i ≠ 0 ∨ b i ≠ 0)
    (hdist : Set.InjOn (fun i => equationLine (a i) (b i) (c i)) (↑s : Set ι))
    (hdir : ∃ i ∈ s, ∃ j ∈ s, a i * b j ≠ a j * b i) :
    let U : Set Point := {p | ∀ i ∈ s, p ∉ equationLine (a i) (b i) (c i)}
    (components U).Finite ∧
      (components U).ncard = {C | C ∈ components U ∧ Bornology.IsBounded C}.ncard +
        2 * s.card := by
  classical
  intro U
  obtain ⟨t,ht⟩ := exists_good_shear s a b hn
  let m (i : ι) := -a i / (b i - a i * t)
  let d (i : ι) := c i / (b i - a i * t)
  have he : shear t '' U = complement s m d := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩ i hi h
      exact hx i hi ((shear_line_iff _ _ _ _ x (ht i hi)).mpr (sub_eq_zero.mp h))
    · intro hp
      refine ⟨(shear t).symm p,?_,by simp⟩
      intro i hi h
      have hh := (shear_line_iff _ _ _ _ _ (ht i hi)).mp h
      rw [Homeomorph.apply_symm_apply] at hh
      exact hp i hi (sub_eq_zero.mpr hh)
  have hm : Set.InjOn (fun i => (m i,d i)) (↑s : Set ι) := by
    intro i hi j hj hij
    have he₁ := congrArg Prod.fst hij
    have he₂ := congrArg Prod.snd hij
    change m i = m j at he₁
    change d i = d j at he₂
    apply hdist hi hj
    ext p
    rw [shear_line_iff _ _ _ _ _ (ht i hi),shear_line_iff _ _ _ _ _ (ht j hj)]
    change ((shear t p).2 = m i * (shear t p).1 + d i) ↔
      ((shear t p).2 = m j * (shear t p).1 + d j)
    rw [he₁,he₂]
  obtain ⟨i,hi,j,hj,hij⟩ := hdir
  have hmij : m i ≠ m j := by
    intro hh
    change -a i / (b i-a i*t) = -a j / (b j-a j*t) at hh
    have hh' := (div_eq_div_iff (ht i hi) (ht j hj)).mp hh
    apply hij
    linear_combination -hh'
  have hcount := region_count_difference s m d hm ⟨i,hi,j,hj,hmij⟩
  have hc := count_image (shear t) U (shear_bounded_iff t)
  rw [he] at hc
  change (regions s m d).ncard = _ ∧
    {C | C ∈ regions s m d ∧ Bornology.IsBounded C}.ncard = _ at hc
  refine ⟨?_,?_⟩
  · have hfin := regions_finite s m d
    change (components (complement s m d)).Finite at hfin
    rw [← he, components_image] at hfin
    exact hfin.of_finite_image (Set.image_injective.mpr (shear t).injective).injOn
  · rwa [hc.1,hc.2] at hcount


end Team5.Exterior

namespace A343755TriangleRegions

abbrev Point := ℝ × ℝ

/-- The affine image of the equilateral triangle with corner coordinates
(0,0), (n,0), and (0,n). An invertible affine map preserves bounded regions. -/
def boundaryPoints (n : ℕ) : Set Point :=
  {p | ∃ i : Fin (n + 1),
    p = ((i.val : ℝ), 0) ∨ p = (0, (i.val : ℝ)) ∨
      p = ((i.val : ℝ), (n : ℝ) - (i.val : ℝ))}

def fullLine (p q : Point) : Set Point :=
  {x | (q.1 - p.1) * (x.2 - p.2) = (q.2 - p.2) * (x.1 - p.1)}

def complementOfLines (n : ℕ) : Set Point :=
  {x | ¬ ∃ p ∈ boundaryPoints n, ∃ q ∈ boundaryPoints n, p ≠ q ∧ x ∈ fullLine p q}

def regions (n : ℕ) : Set (Set Point) :=
  {C | ∃ x ∈ complementOfLines n, C = connectedComponentIn (complementOfLines n) x}

noncomputable def totalRegions (n : ℕ) : ℕ := (regions n).ncard

noncomputable def boundedRegions (n : ℕ) : ℕ :=
  {C | C ∈ regions n ∧ Bornology.IsBounded C}.ncard

def polynomialClaim : Prop :=
  ∀ n : ℕ, 1 ≤ n → totalRegions n = boundedRegions n + 6 * (n ^ 2 + 1 - n)

def radixPolynomial (b : ℕ) : ℕ := 6 * (b ^ 2 + b + 1)

def literal666 (b : ℕ) : Option ℕ := if 7 ≤ b then some (radixPolynomial b) else none

theorem radix_polynomial_shift (n : ℕ) (hn : 1 ≤ n) :
    radixPolynomial (n - 1) = 6 * (n ^ 2 + 1 - n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  unfold radixPolynomial
  have h : (m + 1) ^ 2 + 1 - (m + 1) = m ^ 2 + m + 1 := by
    apply Nat.sub_eq_of_eq_add
    ring
  rw [h]
  simp

theorem printed_radix_boundary :
    literal666 (7 - 1) = none ∧
      radixPolynomial (7 - 1) = 258 ∧ literal666 (8 - 1) = some 342 := by
  decide

theorem literal_shift (n : ℕ) (hn : 8 ≤ n) :
    literal666 (n - 1) = some (6 * (n ^ 2 + 1 - n)) := by
  unfold literal666
  rw [if_pos (by omega), radix_polynomial_shift n (by omega)]

def literalClaimFrom (threshold : ℕ) : Prop :=
  ∀ n : ℕ, threshold ≤ n → ∃ d, literal666 (n - 1) = some d ∧
    totalRegions n = boundedRegions n + d

theorem literal_printed_claim_fails_at_seven : ¬ literalClaimFrom 7 := by
  intro h
  obtain ⟨d, hd, _⟩ := h 7 (by decide)
  rw [printed_radix_boundary.1] at hd
  cases hd

theorem literal_corrected_claim_from_polynomial (h : polynomialClaim) : literalClaimFrom 8 := by
  intro n hn
  exact ⟨_, literal_shift n hn, h n (by omega)⟩

/-- The pair count, insertion count and finite-graph Euler count imply the
claimed difference. The three formula hypotheses are the geometric inputs. -/
theorem region_difference_from_incidence (n L total bounded incidence : ℤ)
    (hLines : 2 * L = (3 * n) * (3 * n - 1) - 3 * n * (n + 1) + 6)
    (hTotal : total = 1 + L + incidence)
    (hBounded : bounded = 1 - L + incidence) :
    total = bounded + 6 * (n ^ 2 - n + 1) := by
  have hh : (3 * n) * (3 * n - 1) - 3 * n * (n + 1) + 6 =
      6 * (n ^ 2 - n + 1) := by ring
  rw [hh] at hLines
  omega

/-- Side lines, corner-to-opposite-side-interior lines, and lines through
interior points on two different sides. The geometric bijection is separate. -/
abbrev LineInventory (k : ℕ) := Fin 3 ⊕ (Fin 3 × Fin k) ⊕ (Fin 3 × Fin k × Fin k)

theorem card_line_inventory (k : ℕ) :
    Fintype.card (LineInventory k) = 3 * (k ^ 2 + k + 1) := by
  simp [LineInventory]
  ring

/-- The graph on lines with edges between different directions is connected
when there are two directions. Used to rule out repeated exterior sign cells. -/
theorem constant_on_nonparallel_pairs {L D C : Type*} (direction : L → D) (color : L → C)
    (u v : L) (huv : direction u ≠ direction v)
    (h : ∀ a b : L, direction a ≠ direction b → color a = color b) :
    ∀ a b : L, color a = color b := by
  classical
  intro a b
  by_cases hab : direction a = direction b
  · by_cases hau : direction a = direction u
    · have hav : direction a ≠ direction v := by rwa [hau]
      exact (h a v hav).trans (h b v (by rwa [← hab])).symm
    · exact (h a u hau).trans (h b u (by rwa [← hab])).symm
  · exact h a b hab

def inTriangle (n : ℝ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ n

def onSupportingSide (n : ℝ) (p : Point) : Prop :=
  p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = n

private theorem zero_weighted_sum {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < t) (ht' : t < 1) (h : (1 - t) * a + t * b = 0) :
    a = 0 ∧ b = 0 := by
  have h1t : 0 < 1 - t := by linarith
  have ha0 := mul_nonneg h1t.le ha
  have hb0 := mul_nonneg ht.le hb
  have hae : (1 - t) * a = 0 := by linarith
  have hbe : t * b = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hae).resolve_left h1t.ne',
    (mul_eq_zero.mp hbe).resolve_left ht.ne'⟩

/-- If a strict interior point of a chord is on a supporting side, then
both endpoints are on that same side. -/
theorem strict_chord_boundary_forces_shared_side (n : ℝ) (p q : Point) (t : ℝ)
    (hp : inTriangle n p) (hq : inTriangle n q) (ht : 0 < t) (ht' : t < 1)
    (h : onSupportingSide n
      ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)) :
    (p.1 = 0 ∧ q.1 = 0) ∨ (p.2 = 0 ∧ q.2 = 0) ∨
      (p.1 + p.2 = n ∧ q.1 + q.2 = n) := by
  rcases h with h | h | h
  · exact Or.inl (zero_weighted_sum hp.1 hq.1 ht ht' h)
  · exact Or.inr (Or.inl (zero_weighted_sum hp.2.1 hq.2.1 ht ht' h))
  · have hps : 0 ≤ n - (p.1 + p.2) := sub_nonneg.mpr hp.2.2
    have hqs : 0 ≤ n - (q.1 + q.2) := sub_nonneg.mpr hq.2.2
    change ((1 - t) * p.1 + t * q.1) + ((1 - t) * p.2 + t * q.2) = n at h
    have he : (1 - t) * (n - (p.1 + p.2)) + t * (n - (q.1 + q.2)) = 0 := by
      calc
        _ = n - (((1 - t) * p.1 + t * q.1) + ((1 - t) * p.2 + t * q.2)) := by ring
        _ = 0 := by rw [h, sub_self]
    obtain ⟨h₁, h₂⟩ := zero_weighted_sum hps hqs ht ht' he
    exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- On a line joining two boundary points on no common side, the only
triangle boundary points are the endpoints. The parameterization also
handles points on the extensions outside the segment. -/
theorem nonside_param_boundary_endpoints (n : ℝ) (p q : Point) (t : ℝ)
    (hp : inTriangle n p) (hq : inTriangle n q)
    (hpb : onSupportingSide n p) (hqb : onSupportingSide n q)
    (hsep : ¬ ((p.1 = 0 ∧ q.1 = 0) ∨ (p.2 = 0 ∧ q.2 = 0) ∨
      (p.1 + p.2 = n ∧ q.1 + q.2 = n)))
    (hr : inTriangle n ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2))
    (hrb : onSupportingSide n ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2)) :
    t = 0 ∨ t = 1 := by
  have hl (a b : ℝ) (ha : a = 0) (hb : 0 < b) (h : 0 ≤ (1-t)*a+t*b) : 0 ≤ t := by
    rw [ha, mul_zero, zero_add] at h
    exact nonneg_of_mul_nonneg_left h hb
  have hu (a b : ℝ) (ha : 0 < a) (hb : b = 0) (h : 0 ≤ (1-t)*a+t*b) : t ≤ 1 := by
    rw [hb, mul_zero, add_zero] at h
    have hh := nonneg_of_mul_nonneg_left h ha
    linarith
  have hrs : 0 ≤ (1-t)*(n-(p.1+p.2))+t*(n-(q.1+q.2)) := by
    calc
      0 ≤ n - (((1-t)*p.1+t*q.1) + ((1-t)*p.2+t*q.2)) := sub_nonneg.mpr hr.2.2
      _ = _ := by ring
  have hlow : 0 ≤ t := by
    rcases hpb with hz | hz | hz
    · exact hl _ _ hz (lt_of_le_of_ne hq.1 (fun h => hsep (Or.inl ⟨hz,h.symm⟩))) hr.1
    · exact hl _ _ hz (lt_of_le_of_ne hq.2.1
        (fun h => hsep (Or.inr (Or.inl ⟨hz,h.symm⟩)))) hr.2.1
    · exact hl _ _ (by linarith) (sub_pos.mpr (lt_of_le_of_ne hq.2.2
        (fun h => hsep (Or.inr (Or.inr ⟨hz,h⟩))))) hrs
  have hhigh : t ≤ 1 := by
    rcases hqb with hz | hz | hz
    · exact hu _ _ (lt_of_le_of_ne hp.1 (fun h => hsep (Or.inl ⟨h.symm,hz⟩))) hz hr.1
    · exact hu _ _ (lt_of_le_of_ne hp.2.1
        (fun h => hsep (Or.inr (Or.inl ⟨h.symm,hz⟩)))) hz hr.2.1
    · exact hu _ _ (sub_pos.mpr (lt_of_le_of_ne hp.2.2
        (fun h => hsep (Or.inr (Or.inr ⟨h,hz⟩))))) (by linarith) hrs
  by_cases h₀ : t = 0
  · exact Or.inl h₀
  by_cases h₁ : t = 1
  · exact Or.inr h₁
  exact False.elim (hsep (strict_chord_boundary_forces_shared_side n p q t hp hq
    (by exact lt_of_le_of_ne hlow (Ne.symm h₀)) (lt_of_le_of_ne hhigh h₁) hrb))


end A343755TriangleRegions

namespace A343755Assembly

open OMA.S_oeis_a343755
open A343755TriangleRegions (LineInventory card_line_inventory)

private def normalX (p q : Point) : ℝ := p.2 - q.2
private def normalY (p q : Point) : ℝ := q.1 - p.1
private def intercept (p q : Point) : ℝ := normalX p q * p.1 + normalY p q * p.2

private theorem equation_eq_line (p q : Point) :
    Team5.Exterior.equationLine (normalX p q) (normalY p q) (intercept p q) =
      fullLine p q := by
  ext x
  change normalX p q * x.1 + normalY p q * x.2 = intercept p q ↔ _
  change _ ↔ (q.1 - p.1) * (x.2 - p.2) = (q.2 - p.2) * (x.1 - p.1)
  unfold intercept normalX normalY
  constructor <;> intro h <;> linear_combination h

theorem mem_fullLine_left (p q : Point) : p ∈ fullLine p q := by
  change (q.1 - p.1) * (p.2 - p.2) = (q.2 - p.2) * (p.1 - p.1)
  ring

theorem mem_fullLine_right (p q : Point) : q ∈ fullLine p q := by
  change (q.1 - p.1) * (q.2 - p.2) = (q.2 - p.2) * (q.1 - p.1)
  ring

theorem fullLine_symm (p q : Point) : fullLine p q = fullLine q p := by
  ext x
  change (q.1-p.1)*(x.2-p.2) = (q.2-p.2)*(x.1-p.1) ↔
    (p.1-q.1)*(x.2-q.2) = (p.2-q.2)*(x.1-q.1)
  constructor <;> intro h <;> linear_combination -h

theorem fullLine_vertical {p q : Point} (hne : p ≠ q) (hp : p.1 = 0) (hq : q.1 = 0) :
    fullLine p q = {x | x.1 = 0} := by
  have hd : q.2-p.2 ≠ 0 :=
    fun h => hne (Prod.ext (hp.trans hq.symm) (sub_eq_zero.mp h).symm)
  ext x
  change (q.1-p.1)*(x.2-p.2) = (q.2-p.2)*(x.1-p.1) ↔ x.1 = 0
  rw [hp, hq, sub_self, sub_zero, zero_mul, eq_comm (a := (0 : ℝ)), mul_eq_zero]
  exact or_iff_right hd

theorem fullLine_horizontal {p q : Point} (hne : p ≠ q) (hp : p.2 = 0) (hq : q.2 = 0) :
    fullLine p q = {x | x.2 = 0} := by
  have hd : q.1-p.1 ≠ 0 :=
    fun h => hne (Prod.ext (sub_eq_zero.mp h).symm (hp.trans hq.symm))
  ext x
  change (q.1-p.1)*(x.2-p.2) = (q.2-p.2)*(x.1-p.1) ↔ x.2 = 0
  rw [hp, hq, sub_zero, sub_self, zero_mul, mul_eq_zero]
  exact or_iff_right hd

theorem fullLine_diagonal {n : ℝ} {p q : Point}
    (hne : p ≠ q) (hp : p.1+p.2 = n) (hq : q.1+q.2 = n) :
    fullLine p q = {x | x.1+x.2 = n} := by
  have hd : q.1-p.1 ≠ 0 := by
    intro h
    apply hne
    exact Prod.ext (by linarith) (by linarith)
  have hy : q.2-p.2 = -(q.1-p.1) := by linarith
  ext x
  change (q.1-p.1)*(x.2-p.2) = (q.2-p.2)*(x.1-p.1) ↔ x.1+x.2 = n
  rw [hy]
  constructor
  · intro h
    have hz : (q.1-p.1)*(x.1+x.2-n) = 0 := by
      linear_combination h + (q.1-p.1)*hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd)
  · intro h
    linear_combination (q.1-p.1)*(h-hp)

theorem fullLine_param {p q r : Point} (hpq : p ≠ q) (hr : r ∈ fullLine p q) :
    ∃ t : ℝ, r = ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2) := by
  change (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1) at hr
  by_cases h : q.1 - p.1 = 0
  · have hy : q.2 - p.2 ≠ 0 := by
      intro hy
      exact hpq (Prod.ext (sub_eq_zero.mp h).symm (sub_eq_zero.mp hy).symm)
    have hx : r.1 = p.1 := by
      rw [h, zero_mul, eq_comm, mul_eq_zero] at hr
      exact sub_eq_zero.mp (hr.resolve_left hy)
    refine ⟨(r.2-p.2)/(q.2-p.2), Prod.ext ?_ ?_⟩
    · rw [hx, sub_eq_zero.mp h]
      ring
    · field_simp
      ring
  · refine ⟨(r.1-p.1)/(q.1-p.1), Prod.ext ?_ ?_⟩
    · field_simp
      ring
    · field_simp
      linear_combination hr

open A343755TriangleRegions (inTriangle onSupportingSide nonside_param_boundary_endpoints)

theorem boundary_geometry {n : ℕ} {p : Point} (h : p ∈ boundaryPoints n) :
    inTriangle n p ∧ onSupportingSide n p := by
  obtain ⟨i, hi⟩ := h
  have hn : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i.val ≤ n by omega)
  have hi₀ : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  rcases hi with rfl | rfl | rfl
  · exact ⟨⟨hi₀, le_rfl, by simpa only [add_zero] using hn⟩, Or.inr (Or.inl rfl)⟩
  · exact ⟨⟨le_rfl, hi₀, by simpa only [zero_add] using hn⟩, Or.inl rfl⟩
  · exact ⟨⟨hi₀, sub_nonneg.mpr hn, by simp⟩, Or.inr (Or.inr (by simp))⟩

theorem nonside_boundary_pair {n : ℕ} {p q r : Point}
    (hp : p ∈ boundaryPoints n) (hq : q ∈ boundaryPoints n)
    (hr : r ∈ boundaryPoints n) (hpq : p ≠ q)
    (hsep : ¬ ((p.1 = 0 ∧ q.1 = 0) ∨ (p.2 = 0 ∧ q.2 = 0) ∨
      (p.1 + p.2 = n ∧ q.1 + q.2 = n))) (h : r ∈ fullLine p q) :
    r = p ∨ r = q := by
  obtain ⟨t, rfl⟩ := fullLine_param hpq h
  obtain ⟨hp₁, hp₂⟩ := boundary_geometry hp
  obtain ⟨hq₁, hq₂⟩ := boundary_geometry hq
  obtain ⟨hr₁, hr₂⟩ := boundary_geometry hr
  rcases nonside_param_boundary_endpoints n p q t hp₁ hq₁ hp₂ hq₂ hsep hr₁ hr₂ with rfl | rfl
  · left
    simp
  · right
    simp

/-- A complete list of distinct lines of the faithful triangle arrangement. -/
structure Inventory (n k : ℕ) where
  first : LineInventory k → Point
  second : LineInventory k → Point
  first_boundary : ∀ i, first i ∈ boundaryPoints n
  second_boundary : ∀ i, second i ∈ boundaryPoints n
  endpoints_ne : ∀ i, first i ≠ second i
  distinct : Function.Injective (fun i => fullLine (first i) (second i))
  covers : ∀ p ∈ boundaryPoints n, ∀ q ∈ boundaryPoints n, p ≠ q →
    ∃ i, fullLine p q = fullLine (first i) (second i)

private theorem axes_witness {n k : ℕ} (hpos : 1 ≤ n) (e : Inventory n k) :
    ∃ i j,
      normalX (e.first i) (e.second i) * normalY (e.first j) (e.second j) ≠
      normalX (e.first j) (e.second j) * normalY (e.first i) (e.second i) := by
  have h₀ : ((0, 0) : Point) ∈ boundaryPoints n :=
    ⟨⟨0, by omega⟩, Or.inl (by simp)⟩
  have h₁ : ((1, 0) : Point) ∈ boundaryPoints n :=
    ⟨⟨1, by omega⟩, Or.inl (by simp)⟩
  have h₂ : ((0, 1) : Point) ∈ boundaryPoints n :=
    ⟨⟨1, by omega⟩, Or.inr (Or.inl (by simp))⟩
  have hn₁ : ((0, 0) : Point) ≠ (1, 0) := by simp
  have hn₂ : ((0, 0) : Point) ≠ (0, 1) := by simp
  obtain ⟨i, hi⟩ := e.covers (0, 0) h₀ (1, 0) h₁ hn₁
  obtain ⟨j, hj⟩ := e.covers (0, 0) h₀ (0, 1) h₂ hn₂
  have hy (p : Point) (h : p ∈ fullLine (0, 0) (1, 0)) : p.2 = 0 := by
    change (1-0:ℝ) * (p.2-0) = (0-0:ℝ) * (p.1-0) at h
    simpa using h
  have hx (p : Point) (h : p ∈ fullLine (0, 0) (0, 1)) : p.1 = 0 := by
    change (0-0:ℝ) * (p.2-0) = (1-0:ℝ) * (p.1-0) at h
    simpa using h.symm
  have hi₁ := hy _ (hi.symm ▸ mem_fullLine_left (e.first i) (e.second i))
  have hi₂ := hy _ (hi.symm ▸ mem_fullLine_right (e.first i) (e.second i))
  have hj₁ := hx _ (hj.symm ▸ mem_fullLine_left (e.first j) (e.second j))
  have hj₂ := hx _ (hj.symm ▸ mem_fullLine_right (e.first j) (e.second j))
  have hib : (e.second i).1 - (e.first i).1 ≠ 0 := by
    intro h
    exact e.endpoints_ne i (Prod.ext (sub_eq_zero.mp h).symm (hi₁.trans hi₂.symm))
  have hja : (e.first j).2 - (e.second j).2 ≠ 0 := by
    intro h
    exact e.endpoints_ne j (Prod.ext (hj₁.trans hj₂.symm) (sub_eq_zero.mp h))
  refine ⟨i, j, ?_⟩
  simp only [normalX, normalY, hi₁, hi₂, hj₁, hj₂, sub_self, zero_mul]
  exact (mul_ne_zero hja hib).symm

theorem count_of_inventory {n k : ℕ} (hpos : 1 ≤ n) (e : Inventory n k) :
    totalRegions n = boundedRegions n + 2 * (3 * (k ^ 2 + k + 1)) := by
  classical
  let a i := normalX (e.first i) (e.second i)
  let b i := normalY (e.first i) (e.second i)
  let c i := intercept (e.first i) (e.second i)
  have he i : Team5.Exterior.equationLine (a i) (b i) (c i) =
      fullLine (e.first i) (e.second i) := equation_eq_line _ _
  have hn : ∀ i ∈ (Finset.univ : Finset (LineInventory k)), a i ≠ 0 ∨ b i ≠ 0 := by
    intro i _
    by_contra! h
    apply e.endpoints_ne i
    exact Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1)
  have hd : Set.InjOn (fun i => Team5.Exterior.equationLine (a i) (b i) (c i))
      (↑(Finset.univ : Finset (LineInventory k)) : Set (LineInventory k)) := by
    intro i _ j _ h
    exact e.distinct ((he i).symm.trans (h.trans (he j)))
  obtain ⟨i, j, hij⟩ := axes_witness hpos e
  have h := Team5.Exterior.equation_region_count Finset.univ a b c hn hd
    ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hij⟩
  have hU : complementOfLines n =
      {p | ∀ i ∈ (Finset.univ : Finset (LineInventory k)),
        p ∉ Team5.Exterior.equationLine (a i) (b i) (c i)} := by
    ext x
    constructor
    · intro hx i _ hi
      exact hx ⟨e.first i, e.first_boundary i, e.second i, e.second_boundary i,
        e.endpoints_ne i, he i ▸ hi⟩
    · intro hx hex
      obtain ⟨p, hp, q, hq, hpq, hxL⟩ := hex
      obtain ⟨i, hi⟩ := e.covers p hp q hq hpq
      exact hx i (Finset.mem_univ i) ((hi.trans (he i).symm) ▸ hxL)
  change (Team5.Exterior.components _).Finite ∧ _ at h
  have hc := h.2
  rw [← hU, Finset.card_univ, card_line_inventory] at hc
  exact hc

theorem main_of_inventories (h : ∀ k : ℕ, Inventory (k + 1) k) :
    type_of% @OMA.S_oeis_a343755.main := by
  have hp (n : ℕ) (hn : 1 ≤ n) :
      totalRegions n = boundedRegions n + 6 * (n ^ 2 + 1 - n) := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    rw [count_of_inventory (by omega) (h k)]
    congr 1
    have he : (k + 1) ^ 2 + 1 = (k ^ 2 + k + 1) + (k + 1) := by ring
    rw [he, Nat.add_sub_cancel]
    ring
  exact ⟨hp, fun n hn => by
    have hn' : 1 ≤ n := by omega
    rw [hp n hn', ← A343755TriangleRegions.radix_polynomial_shift n hn']
    rfl⟩

end A343755Assembly

namespace Team5.Boundary

open OMA.S_oeis_a343755

/-- Every boundary index is an initial endpoint, a terminal endpoint, or an
interior index measured from one. This includes the case of zero interiors. -/
private theorem index_cases (k : ℕ) (i : Fin (k + 1 + 1)) :
    i.val = 0 ∨ i.val = k + 1 ∨ ∃ j : Fin k, i.val = j.val + 1 := by
  by_cases h0 : i.val = 0
  · exact Or.inl h0
  by_cases h1 : i.val = k + 1
  · exact Or.inr (Or.inl h1)
  have hb := i.isLt
  exact Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, by simp; omega⟩)

/-- Exact boundary membership in the pending statement, classified by the
three corners or the three side-interior parametrizations. -/
theorem boundary_labels (k : ℕ) (p : Point) :
    p ∈ boundaryPoints (k + 1) ↔
      p = (0, 0) ∨
      p = (((k + 1 : ℕ) : ℝ), 0) ∨
      p = (0, ((k + 1 : ℕ) : ℝ)) ∨
      ∃ j : Fin k,
        p = (((j.val + 1 : ℕ) : ℝ), 0) ∨
        p = (0, ((j.val + 1 : ℕ) : ℝ)) ∨
        p = (((j.val + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ)) := by
  constructor
  · rintro ⟨i, hp⟩
    rcases index_cases k i with h | h | ⟨j,h⟩
    · rcases hp with hp | hp | hp
      · exact Or.inl (by simpa [h] using hp)
      · exact Or.inl (by simpa [h] using hp)
      · exact Or.inr (Or.inr (Or.inl (by simpa [h] using hp)))
    · rcases hp with hp | hp | hp
      · exact Or.inr (Or.inl (by simpa [h] using hp))
      · exact Or.inr (Or.inr (Or.inl (by simpa [h] using hp)))
      · exact Or.inr (Or.inl (by simpa [h] using hp))
    · exact Or.inr (Or.inr (Or.inr ⟨j, by simpa only [h] using hp⟩))
  · rintro (h | h | h | ⟨j,h⟩)
    · exact ⟨⟨0, by omega⟩, Or.inl (by simpa using h)⟩
    · exact ⟨⟨k+1, by omega⟩, Or.inl h⟩
    · exact ⟨⟨k+1, by omega⟩, Or.inr (Or.inl h)⟩
    · exact ⟨⟨j.val+1, by have := j.isLt; omega⟩, h⟩


end Team5.Boundary

namespace A343755Inventory

open OMA.S_oeis_a343755 A343755Assembly
open A343755TriangleRegions (LineInventory)

abbrev Label (k : ℕ) := Fin 3 ⊕ (Fin 3 × Fin k)

def corner (k : ℕ) (i : Fin 3) : Point :=
  (![ ((k+1 : ℕ), 0), (0, (k+1 : ℕ)), (0, 0) ] : Fin 3 → Point) i

def interior (k : ℕ) (i : Fin 3) (j : Fin k) : Point :=
  let t : ℝ := (j.val + 1 : ℕ)
  (![ (0, t), (t, 0), (t, (k+1 : ℕ) - t) ] : Fin 3 → Point) i

def point (k : ℕ) : Label k → Point
  | .inl i => corner k i
  | .inr (i,j) => interior k i j

def slack (k : ℕ) (p : Point) (i : Fin 3) : ℝ :=
  (![p.1, p.2, (k+1 : ℕ) - (p.1+p.2)] : Fin 3 → ℝ) i

theorem param_bounds {k : ℕ} (j : Fin k) :
    0 < ((j.val + 1 : ℕ) : ℝ) ∧ ((j.val + 1 : ℕ) : ℝ) < (k+1 : ℕ) := by
  constructor <;> exact_mod_cast (by omega : _)

theorem corner_slack (k : ℕ) (i s : Fin 3) :
    slack k (corner k i) s = 0 ↔ i ≠ s := by
  fin_cases i <;> fin_cases s <;> simp [slack, corner] <;> positivity

theorem interior_slack (k : ℕ) (i s : Fin 3) (j : Fin k) :
    slack k (interior k i j) s = 0 ↔ i = s := by
  obtain ⟨hj, hj'⟩ := param_bounds j
  push_cast at hj hj'
  fin_cases i <;> fin_cases s <;> simp [slack, interior] <;> linarith

theorem point_injective (k : ℕ) : Function.Injective (point k) := by
  rintro (i | ⟨i,j⟩) (a | ⟨a,b⟩) h <;> simp only [point] at h
  · congr 1
    by_contra hne
    exact (corner_slack k i i).mp (by rw [h]; exact (corner_slack k a i).mpr (Ne.symm hne)) rfl
  · show Sum.inl i = Sum.inr (a,b)
    obtain ⟨s, hsi, hsa⟩ : ∃ s : Fin 3, s ≠ i ∧ s ≠ a := by
      fin_cases i <;> fin_cases a <;> first
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
    exact (hsa ((interior_slack k a s b).mp (by rw [← h]; exact (corner_slack k i s).mpr (Ne.symm hsi))).symm).elim
  · show Sum.inr (i,j) = Sum.inl a
    obtain ⟨s, hsi, hsa⟩ : ∃ s : Fin 3, s ≠ i ∧ s ≠ a := by
      fin_cases i <;> fin_cases a <;> first
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
    exact (hsi ((interior_slack k i s j).mp (by rw [h]; exact (corner_slack k a s).mpr (Ne.symm hsa))).symm).elim
  · have he : a = i := (interior_slack k a i b).mp (by rw [← h]; exact (interior_slack k i i j).mpr rfl)
    subst a
    congr 2
    apply Fin.ext
    fin_cases i
    · have hh := congrArg Prod.snd h
      simp [interior] at hh
      omega
    · have hh := congrArg Prod.fst h
      simp [interior] at hh
      omega
    · have hh := congrArg Prod.fst h
      simp [interior] at hh
      omega


theorem point_boundary (k : ℕ) (l : Label k) : point k l ∈ boundaryPoints (k+1) := by
  rcases l with i | ⟨i,j⟩
  · fin_cases i
    · exact ⟨⟨k+1, by omega⟩, Or.inl rfl⟩
    · exact ⟨⟨k+1, by omega⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨⟨0, by omega⟩, Or.inl (by simp [point, corner])⟩
  · fin_cases i
    · exact ⟨⟨j.val+1, by omega⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨⟨j.val+1, by omega⟩, Or.inl rfl⟩
    · exact ⟨⟨j.val+1, by omega⟩, Or.inr (Or.inr rfl)⟩

abbrev Chord (k : ℕ) := (Fin 3 × Fin k) ⊕ (Fin 3 × Fin k × Fin k)

def sideCorners (i : Fin 3) : Fin 3 × Fin 3 :=
  (![ (1,2), (0,2), (0,1) ] : Fin 3 → Fin 3 × Fin 3) i

def chordEnds {k : ℕ} : Chord k → Label k × Label k
  | .inl (i,j) => (.inl i, .inr (i,j))
  | .inr (i,j,l) => (.inr ((sideCorners i).1,j), .inr ((sideCorners i).2,l))

def ends {k : ℕ} : LineInventory k → Label k × Label k
  | .inl i => (.inl (sideCorners i).1, .inl (sideCorners i).2)
  | .inr c => chordEnds c

theorem sideCorners_ne (i : Fin 3) : (sideCorners i).1 ≠ (sideCorners i).2 := by
  fin_cases i <;> decide

theorem chordEnds_ne {k : ℕ} (c : Chord k) : (chordEnds c).1 ≠ (chordEnds c).2 := by
  rcases c with ⟨i,j⟩ | ⟨i,j,l⟩
  · simp [chordEnds]
  · simpa [chordEnds] using fun h : (sideCorners i).1 = (sideCorners i).2 ∧ j = l =>
      sideCorners_ne i h.1

theorem ends_ne {k : ℕ} (i : LineInventory k) : (ends i).1 ≠ (ends i).2 := by
  cases i with
  | inl s => simpa [ends] using sideCorners_ne s
  | inr c => exact chordEnds_ne c

theorem chord_separate {k : ℕ} (c : Chord k) (s : Fin 3) :
    ¬ (slack k (point k (chordEnds c).1) s = 0 ∧
       slack k (point k (chordEnds c).2) s = 0) := by
  rcases c with ⟨i,j⟩ | ⟨i,j,l⟩
  · simp [chordEnds, point, corner_slack, interior_slack]
  · simp only [chordEnds, point, interior_slack]
    exact fun h => sideCorners_ne i (h.1.trans h.2.symm)

theorem no_common_support {k : ℕ} (c : Chord k) :
    let p := point k (chordEnds c).1
    let q := point k (chordEnds c).2
    ¬ ((p.1 = 0 ∧ q.1 = 0) ∨ (p.2 = 0 ∧ q.2 = 0) ∨
      (p.1 + p.2 = (k+1 : ℕ) ∧ q.1 + q.2 = (k+1 : ℕ))) := by
  dsimp only
  rintro (h | h | h)
  · exact chord_separate c 0 h
  · exact chord_separate c 1 h
  · exact chord_separate c 2 ⟨sub_eq_zero.mpr h.1.symm, sub_eq_zero.mpr h.2.symm⟩

def support (k : ℕ) (s : Fin 3) : Set Point := {p | slack k p s = 0}

theorem on_support_line {k : ℕ} {p q : Point} (s : Fin 3) (hne : p ≠ q)
    (hp : p ∈ support k s) (hq : q ∈ support k s) : fullLine p q = support k s := by
  fin_cases s
  · exact fullLine_vertical hne hp hq
  · exact fullLine_horizontal hne hp hq
  · rw [fullLine_diagonal hne (sub_eq_zero.mp hp).symm (sub_eq_zero.mp hq).symm]
    ext r
    change r.1 + r.2 = (k+1 : ℕ) ↔ (k+1 : ℕ) - (r.1+r.2) = 0
    rw [sub_eq_zero, eq_comm]

theorem sideCorners_mem (k : ℕ) (i : Fin 3) :
    corner k (sideCorners i).1 ∈ support k i ∧ corner k (sideCorners i).2 ∈ support k i := by
  constructor <;> apply (corner_slack _ _ _).mpr <;> fin_cases i <;> decide

theorem support_injective (k : ℕ) : Function.Injective (support k) := by
  intro i j h
  by_contra hne
  have hmem : corner k i ∈ support k j := (corner_slack _ _ _).mpr hne
  have hmem' : corner k i ∈ support k i := h.symm ▸ hmem
  exact (corner_slack k i i).mp hmem' rfl

def line {k : ℕ} (i : LineInventory k) : Set Point :=
  fullLine (point k (ends i).1) (point k (ends i).2)

theorem side_line {k : ℕ} (i : Fin 3) : line (.inl i : LineInventory k) = support k i :=
  on_support_line i (fun h => ends_ne (Sum.inl i) (point_injective k h))
    (sideCorners_mem k i).1 (sideCorners_mem k i).2


theorem chordEnds_injective {k : ℕ} : Function.Injective (@chordEnds k) := by
  rintro (⟨i,j⟩ | ⟨i,j,l⟩) (⟨a,b⟩ | ⟨a,b,d⟩) h
  · simpa [chordEnds, Prod.mk.injEq] using h
  · simp [chordEnds, Prod.mk.injEq] at h
  · simp [chordEnds, Prod.mk.injEq] at h
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [chordEnds, Sum.inr.injEq, Prod.mk.injEq] at h₁ h₂
    have he : i = a := by
      fin_cases i <;> fin_cases a <;> simp_all [sideCorners]
    subst a
    simp [h₁.2, h₂.2]

theorem chordEnds_not_swap {k : ℕ} (a b : Chord k) :
    ¬ ((chordEnds a).1 = (chordEnds b).2 ∧ (chordEnds a).2 = (chordEnds b).1) := by
  rcases a with ⟨i,j⟩ | ⟨i,j,l⟩ <;> rcases b with ⟨a,b⟩ | ⟨a,b,d⟩
  all_goals simp only [chordEnds, Sum.inr.injEq, Prod.mk.injEq,
    reduceCtorEq, false_and, and_false, not_false_eq_true]
  intro h
  fin_cases i <;> fin_cases a <;> simp_all [sideCorners]

theorem chord_not_support {k : ℕ} (c : Chord k) (i : Fin 3) :
    line (.inr c) ≠ support k i := by
  intro h
  have h₁ : point k (chordEnds c).1 ∈ line (.inr c) := mem_fullLine_left _ _
  have h₂ : point k (chordEnds c).2 ∈ line (.inr c) := mem_fullLine_right _ _
  rw [h] at h₁ h₂
  exact chord_separate c i ⟨h₁,h₂⟩

theorem line_injective {k : ℕ} : Function.Injective (@line k) := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j
  · rw [side_line, side_line] at h
    exact congrArg Sum.inl (support_injective k h)
  · rw [side_line] at h
    exact (chord_not_support j i h.symm).elim
  · rw [side_line] at h
    exact (chord_not_support i j h).elim
  · have hi : point k (chordEnds i).1 ≠ point k (chordEnds i).2 :=
      fun h => chordEnds_ne i (point_injective k h)
    have hj₁ : point k (chordEnds j).1 ∈ line (.inr j) := mem_fullLine_left _ _
    have hj₂ : point k (chordEnds j).2 ∈ line (.inr j) := mem_fullLine_right _ _
    rw [← h] at hj₁ hj₂
    have h₁ := nonside_boundary_pair (point_boundary k (chordEnds i).1)
      (point_boundary k (chordEnds i).2) (point_boundary k (chordEnds j).1)
      hi (no_common_support i) hj₁
    have h₂ := nonside_boundary_pair (point_boundary k (chordEnds i).1)
      (point_boundary k (chordEnds i).2) (point_boundary k (chordEnds j).2)
      hi (no_common_support i) hj₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      replace h₁ := point_injective k h₁ <;> replace h₂ := point_injective k h₂
    · exact (chordEnds_ne j (h₁.trans h₂.symm)).elim
    · exact congrArg Sum.inr (chordEnds_injective (Prod.ext h₁ h₂)).symm
    · exact (chordEnds_not_swap j i ⟨h₁,h₂⟩).elim
    · exact (chordEnds_ne j (h₁.trans h₂.symm)).elim


theorem point_surjective_on_boundary {k : ℕ} {p : Point} (h : p ∈ boundaryPoints (k+1)) :
    ∃ l : Label k, p = point k l := by
  rcases (Team5.Boundary.boundary_labels k p).mp h with hp | hp | hp | ⟨j, hp | hp | hp⟩
  · exact ⟨.inl 2, hp⟩
  · exact ⟨.inl 0, hp⟩
  · exact ⟨.inl 1, hp⟩
  · exact ⟨.inr (1,j), hp⟩
  · exact ⟨.inr (0,j), hp⟩
  · exact ⟨.inr (2,j), hp⟩

theorem line_covers {k : ℕ} (a b : Label k) (hne : point k a ≠ point k b) :
    ∃ i : LineInventory k, fullLine (point k a) (point k b) = line i := by
  have side (s : Fin 3) (ha : slack k (point k a) s = 0)
      (hb : slack k (point k b) s = 0) :
      fullLine (point k a) (point k b) = line (.inl s) :=
    (on_support_line s hne ha hb).trans (side_line s).symm
  have chord (c : Chord k) (ha : a = (chordEnds c).1) (hb : b = (chordEnds c).2) :
      fullLine (point k a) (point k b) = line (.inr c) := by
    rw [ha, hb]
    rfl
  have chordRev (c : Chord k) (ha : a = (chordEnds c).2) (hb : b = (chordEnds c).1) :
      fullLine (point k a) (point k b) = line (.inr c) := by
    rw [fullLine_symm, ha, hb]
    rfl
  rcases a with i | ⟨i,j⟩ <;> rcases b with s | ⟨s,l⟩
  · obtain ⟨r, hr₁, hr₂⟩ : ∃ r : Fin 3, i ≠ r ∧ s ≠ r := by
      fin_cases i <;> fin_cases s <;> first
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
    exact ⟨.inl r, side r ((corner_slack _ _ _).mpr hr₁) ((corner_slack _ _ _).mpr hr₂)⟩
  · by_cases h : i = s
    · subst s
      exact ⟨.inr (.inl (i,l)), chord (.inl (i,l)) rfl rfl⟩
    · exact ⟨.inl s, side s ((corner_slack _ _ _).mpr h) ((interior_slack _ _ _ _).mpr rfl)⟩
  · by_cases h : i = s
    · subst s
      exact ⟨.inr (.inl (i,j)), chordRev (.inl (i,j)) rfl rfl⟩
    · exact ⟨.inl i, side i ((interior_slack _ _ _ _).mpr rfl) ((corner_slack _ _ _).mpr (Ne.symm h))⟩
  · by_cases h : i = s
    · subst s
      exact ⟨.inl i, side i ((interior_slack _ _ _ _).mpr rfl)
        ((interior_slack _ _ _ _).mpr rfl)⟩
    · fin_cases i <;> fin_cases s
      all_goals first
      | exact (h rfl).elim
      | exact ⟨.inr (.inr (0,j,l)), chord (.inr (0,j,l)) rfl rfl⟩
      | exact ⟨.inr (.inr (1,j,l)), chord (.inr (1,j,l)) rfl rfl⟩
      | exact ⟨.inr (.inr (2,j,l)), chord (.inr (2,j,l)) rfl rfl⟩
      | exact ⟨.inr (.inr (0,l,j)), chordRev (.inr (0,l,j)) rfl rfl⟩
      | exact ⟨.inr (.inr (1,l,j)), chordRev (.inr (1,l,j)) rfl rfl⟩
      | exact ⟨.inr (.inr (2,l,j)), chordRev (.inr (2,l,j)) rfl rfl⟩

def inventory (k : ℕ) : Inventory (k+1) k where
  first i := point k (ends i).1
  second i := point k (ends i).2
  first_boundary i := point_boundary k (ends i).1
  second_boundary i := point_boundary k (ends i).2
  endpoints_ne i := fun h => ends_ne i (point_injective k h)
  distinct := line_injective
  covers := by
    intro p hp q hq hpq
    obtain ⟨a, rfl⟩ := point_surjective_on_boundary hp
    obtain ⟨b, rfl⟩ := point_surjective_on_boundary hq
    exact line_covers a b hpq

end A343755Inventory

theorem OMA.solution : type_of% @OMA.S_oeis_a343755.main :=
  A343755Assembly.main_of_inventories A343755Inventory.inventory
