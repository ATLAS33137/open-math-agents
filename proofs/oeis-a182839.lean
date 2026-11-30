import OMAStatements.S_oeis_a182839

/-!
SPDX-License-Identifier: Apache-2.0
Source conjecture: Omar E. Pol, OEIS A182839.
Lean statement: @amp2600, https://github.com/lefttosolve2/open-math-agents/pull/117234.

Rule 133 definitions adapted from @julianibarz's A182838 statement, PR #108098.
The cumulative proof and Rule 133 closed form are by @julianibarz, PR #108146
(https://github.com/lefttosolve2/open-math-agents/pull/108146), under the
repository's Apache-2.0 license. Changes: use the identical A182839 toothpick
definitions, inline the Rule 133 definitions, rename the helper namespace,
and replace the cumulative conclusion with its first-difference transfer.
-/

namespace OMA.Proof_oeis_a182839

open OMA.S_oeis_a182839

def rule133 (left center right : Bool) : Bool :=
  (133 : ℕ).testBit (4 * left.toNat + 2 * center.toNat + right.toNat)

def cell133 : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | n + 1, i => rule133 (cell133 n (i - 1)) (cell133 n i) (cell133 n (i + 1))

def a267458 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 * n + 1), if cell133 n ((j : ℤ) - n) then 1 else 0


/-!
## Part 1: Closed form for Rule 133 (A267458)
-/

lemma rule133_symm (l c r : Bool) : rule133 l c r = rule133 r c l := by
  cases l <;> cases c <;> cases r <;> rfl

lemma cell133_neg (k : ℕ) (i : ℤ) : cell133 k (-i) = cell133 k i := by
  induction k generalizing i with
  | zero =>
    simp [cell133]
  | succ k ih =>
    simp only [cell133]
    have h1 : -i - 1 = -(i + 1) := by omega
    have h2 : -i + 1 = -(i - 1) := by omega
    rw [h1, h2, ih (i + 1), ih i, ih (i - 1), rule133_symm]

def cellSpec (k : ℕ) (i : ℤ) : Bool :=
  decide (k < i.natAbs ∨ (i % 2 = 0 ∧ i.natAbs ≤ 2 * ((k - 2) / 2)))

lemma cellSpec_neg (k : ℕ) (i : ℤ) : cellSpec k (-i) = cellSpec k i := by
  unfold cellSpec
  simp only [Int.natAbs_neg]
  congr 1
  have : (-i) % 2 = 0 ↔ i % 2 = 0 := by omega
  simp only [this]

lemma cellSpec_nat (k m : ℕ) :
    cellSpec k (m : ℤ) = decide (k < m ∨ (m % 2 = 0 ∧ m ≤ 2 * ((k - 2) / 2))) := by
  unfold cellSpec
  congr 1
  simp only [Int.natAbs_natCast]
  have : ((m : ℤ) % 2 = 0) ↔ (m % 2 = 0) := by omega
  simp only [this]

lemma cell133_one (i : ℤ) : cell133 1 i = cellSpec 1 i := by
  have wlog_nat : ∀ m : ℕ, cell133 1 (m : ℤ) = cellSpec 1 (m : ℤ) := by
    intro m
    rcases m with _ | _ | m
    · decide
    · decide
    · rw [cell133, cell133, cell133, cell133, cellSpec_nat]
      have h1 : ¬ ((m + 2 : ℕ) : ℤ) - 1 = 0 := by omega
      have h2 : ¬ ((m + 2 : ℕ) : ℤ) = 0 := by omega
      have h3 : ¬ ((m + 2 : ℕ) : ℤ) + 1 = 0 := by omega
      have h4 : 1 < m + 2 ∨ ((m + 2) % 2 = 0 ∧ m + 2 ≤ 2 * ((1 - 2) / 2)) := by omega
      rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3, decide_eq_true h4]
      rfl
  rcases Int.eq_nat_or_neg i with ⟨m, rfl | rfl⟩
  · exact wlog_nat m
  · rw [cell133_neg, cellSpec_neg]; exact wlog_nat m

lemma cell133_two (i : ℤ) : cell133 2 i = cellSpec 2 i := by
  have wlog_nat : ∀ m : ℕ, cell133 2 (m : ℤ) = cellSpec 2 (m : ℤ) := by
    intro m
    rcases m with _ | _ | _ | m
    · decide
    · decide
    · decide
    · rw [cell133, cell133_one, cell133_one, cell133_one]
      have hm1 : ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) := by omega
      have hp1 : ((m + 3 : ℕ) : ℤ) + 1 = ((m + 4 : ℕ) : ℤ) := by omega
      rw [hm1, hp1, cellSpec_nat, cellSpec_nat, cellSpec_nat, cellSpec_nat]
      have h1 : 1 < m + 2 ∨ ((m + 2) % 2 = 0 ∧ m + 2 ≤ 2 * ((1 - 2) / 2)) := by omega
      have h2 : 1 < m + 3 ∨ ((m + 3) % 2 = 0 ∧ m + 3 ≤ 2 * ((1 - 2) / 2)) := by omega
      have h3 : 1 < m + 4 ∨ ((m + 4) % 2 = 0 ∧ m + 4 ≤ 2 * ((1 - 2) / 2)) := by omega
      have h4 : 2 < m + 3 ∨ ((m + 3) % 2 = 0 ∧ m + 3 ≤ 2 * ((2 - 2) / 2)) := by omega
      rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4]
      rfl
  rcases Int.eq_nat_or_neg i with ⟨m, rfl | rfl⟩
  · exact wlog_nat m
  · rw [cell133_neg, cellSpec_neg]; exact wlog_nat m

lemma cell133_eq_cellSpec (k : ℕ) (hk : 1 ≤ k) (i : ℤ) :
    cell133 k i = cellSpec k i := by
  induction k, hk using Nat.le_induction generalizing i with
  | base => exact cell133_one i
  | succ k hk ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact cell133_two i
    · have wlog_nonneg : ∀ m : ℕ, cell133 (k + 1) (m : ℤ) = cellSpec (k + 1) (m : ℤ) := by
        intro m
        rw [cell133, ih, ih, ih]
        cases m with
        | zero =>
          have hm1 : ((0 : ℕ) : ℤ) - 1 = -(1 : ℕ) := by omega
          have hp1 : ((0 : ℕ) : ℤ) + 1 = (1 : ℕ) := by omega
          rw [hm1, hp1, cellSpec_neg, cellSpec_nat, cellSpec_nat, cellSpec_nat]
          have h1 : ¬ (k < 1 ∨ (1 % 2 = 0 ∧ 1 ≤ 2 * ((k - 2) / 2))) := by omega
          have h0 : k < 0 ∨ (0 % 2 = 0 ∧ 0 ≤ 2 * ((k - 2) / 2)) := by omega
          have h0' : k + 1 < 0 ∨ (0 % 2 = 0 ∧ 0 ≤ 2 * ((k + 1 - 2) / 2)) := by omega
          rw [decide_eq_false h1, decide_eq_true h0, decide_eq_true h0']
          rfl
        | succ m =>
          have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by omega
          have hp1 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by omega
          rw [hm1, hp1, cellSpec_nat, cellSpec_nat, cellSpec_nat, cellSpec_nat]
          by_cases hgt : k + 1 < m + 1
          · have a : k < m ∨ (m % 2 = 0 ∧ m ≤ 2 * ((k - 2) / 2)) := by omega
            have b : k < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k - 2) / 2)) := by omega
            have c : k < m + 2 ∨ ((m + 2) % 2 = 0 ∧ m + 2 ≤ 2 * ((k - 2) / 2)) := by omega
            have d : k + 1 < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k + 1 - 2) / 2)) := by omega
            rw [decide_eq_true a, decide_eq_true b, decide_eq_true c, decide_eq_true d]; rfl
          · by_cases heq1 : m + 1 = k + 1
            · have a : ¬ (k < m ∨ (m % 2 = 0 ∧ m ≤ 2 * ((k - 2) / 2))) := by omega
              have b : k < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k - 2) / 2)) := by omega
              have c : k < m + 2 ∨ ((m + 2) % 2 = 0 ∧ m + 2 ≤ 2 * ((k - 2) / 2)) := by omega
              have d : ¬ (k + 1 < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k + 1 - 2) / 2))) := by omega
              rw [decide_eq_false a, decide_eq_true b, decide_eq_true c, decide_eq_false d]; rfl
            · by_cases heq2 : m + 1 = k
              · have a : ¬ (k < m ∨ (m % 2 = 0 ∧ m ≤ 2 * ((k - 2) / 2))) := by omega
                have b : ¬ (k < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k - 2) / 2))) := by omega
                have c : k < m + 2 ∨ ((m + 2) % 2 = 0 ∧ m + 2 ≤ 2 * ((k - 2) / 2)) := by omega
                have d : ¬ (k + 1 < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k + 1 - 2) / 2))) := by omega
                rw [decide_eq_false a, decide_eq_false b, decide_eq_true c, decide_eq_false d]; rfl
              · by_cases heq3 : m + 1 = k - 1
                · by_cases hpar : k % 2 = 0
                  · have a : k < m ∨ (m % 2 = 0 ∧ m ≤ 2 * ((k - 2) / 2)) := by omega
                    have b : ¬ (k < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k - 2) / 2))) := by omega
                    have c : ¬ (k < m + 2 ∨ ((m + 2) % 2 = 0 ∧ m + 2 ≤ 2 * ((k - 2) / 2))) := by omega
                    have d : ¬ (k + 1 < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k + 1 - 2) / 2))) := by omega
                    rw [decide_eq_true a, decide_eq_false b, decide_eq_false c, decide_eq_false d]; rfl
                  · have a : ¬ (k < m ∨ (m % 2 = 0 ∧ m ≤ 2 * ((k - 2) / 2))) := by omega
                    have b : ¬ (k < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k - 2) / 2))) := by omega
                    have c : ¬ (k < m + 2 ∨ ((m + 2) % 2 = 0 ∧ m + 2 ≤ 2 * ((k - 2) / 2))) := by omega
                    have d : k + 1 < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k + 1 - 2) / 2)) := by omega
                    rw [decide_eq_false a, decide_eq_false b, decide_eq_false c, decide_eq_true d]; rfl
                · by_cases hpar : (m + 1) % 2 = 0
                  · have a : ¬ (k < m ∨ (m % 2 = 0 ∧ m ≤ 2 * ((k - 2) / 2))) := by omega
                    have b : k < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k - 2) / 2)) := by omega
                    have c : ¬ (k < m + 2 ∨ ((m + 2) % 2 = 0 ∧ m + 2 ≤ 2 * ((k - 2) / 2))) := by omega
                    have d : k + 1 < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k + 1 - 2) / 2)) := by omega
                    rw [decide_eq_false a, decide_eq_true b, decide_eq_false c, decide_eq_true d]; rfl
                  · have a : k < m ∨ (m % 2 = 0 ∧ m ≤ 2 * ((k - 2) / 2)) := by omega
                    have b : ¬ (k < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k - 2) / 2))) := by omega
                    have d : ¬ (k + 1 < m + 1 ∨ ((m + 1) % 2 = 0 ∧ m + 1 ≤ 2 * ((k + 1 - 2) / 2))) := by omega
                    rw [decide_eq_true a, decide_eq_false b, decide_eq_false d]
                    cases (decide (k < m + 2 ∨ ((m + 2) % 2 = 0 ∧ m + 2 ≤ 2 * ((k - 2) / 2)))) <;> rfl
      rcases Int.eq_nat_or_neg i with ⟨m, rfl | rfl⟩
      · exact wlog_nonneg m
      · rw [cell133_neg, cellSpec_neg]; exact wlog_nonneg m

lemma a267458_eq (k : ℕ) (hk : 1 ≤ k) :
    a267458 k = 2 * ((k - 2) / 2) + 1 := by
  unfold a267458
  set M : ℕ := (k - 2) / 2
  have hM : 2 * M ≤ k := by omega
  have hsum :
      (∑ j ∈ Finset.range (2 * k + 1), if cell133 k ((j : ℤ) - k) = true then (1 : ℕ) else 0) =
      ((Finset.range (2 * k + 1)).filter fun j : ℕ => cell133 k ((j : ℤ) - k) = true).card := by
    rw [Finset.card_filter]
  rw [hsum]
  have hfilt :
      (Finset.range (2 * k + 1)).filter (fun j : ℕ => cell133 k ((j : ℤ) - k) = true) =
      (Finset.range (2 * M + 1)).image (fun t : ℕ => k - 2 * M + 2 * t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hc⟩
      rw [cell133_eq_cellSpec k hk, cellSpec] at hc
      simp only [decide_eq_true_eq] at hc
      have hna : ((j : ℤ) - k).natAbs ≤ k := by omega
      have hmod : ((j : ℤ) - k) % 2 = 0 ∧ ((j : ℤ) - k).natAbs ≤ 2 * M := by omega
      refine ⟨(j - (k - 2 * M)) / 2, ?_, ?_⟩ <;> omega
    · rintro ⟨t, ht, rfl⟩
      refine ⟨by omega, ?_⟩
      rw [cell133_eq_cellSpec k hk, cellSpec]
      simp only [decide_eq_true_eq]
      right
      omega
  rw [hfilt, Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]

/-!
## Part 2: Hexagonal-net symmetries, quadrant restriction, and boundary edge count
-/

def P (k : ℕ) : Finset Edge :=
  toothpicks (fun _ => true) ((0, 0), (0, 1)) k

def Q (n : ℕ) : Finset Edge :=
  toothpicks inQuadrant ((0, 1), (1, 2)) n

def rxP (p : Point) : Point := (-p.1, p.2)
def ryP (p : Point) : Point := (p.1, 1 - p.2)
def rxE (e : Edge) : Edge := ((-e.1.1, e.1.2), (-e.2.1, e.2.2))
def ryE (e : Edge) : Edge := ((e.2.1, 1 - e.2.2), (e.1.1, 1 - e.1.2))

def IsHexEdge (e : Edge) : Prop :=
  e.2.2 = e.1.2 + 1 ∧
    ((e.1.2 % 2 = 0 ∧ e.2.1 = e.1.1) ∨
      (e.1.2 % 2 ≠ 0 ∧ (e.2.1 = e.1.1 + 1 ∨ e.2.1 = e.1.1 - 1)))

lemma rxP_invol (p : Point) : rxP (rxP p) = p := by
  rcases p with ⟨x, y⟩; simp [rxP]

lemma ryP_invol (p : Point) : ryP (ryP p) = p := by
  rcases p with ⟨x, y⟩; simp [ryP]

lemma rxE_invol (e : Edge) : rxE (rxE e) = e := by
  rcases e with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩; simp [rxE]

lemma ryE_invol (e : Edge) : ryE (ryE e) = e := by
  rcases e with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩; simp [ryE]

lemma rxE_injective : Function.Injective rxE :=
  Function.LeftInverse.injective rxE_invol

lemma ryE_injective : Function.Injective ryE :=
  Function.LeftInverse.injective ryE_invol

lemma incidentEdges_even (p : Point) (h : p.2 % 2 = 0) :
    incidentEdges p =
      {((p.1, p.2), (p.1, p.2 + 1)),
       ((p.1 - 1, p.2 - 1), (p.1, p.2)),
       ((p.1 + 1, p.2 - 1), (p.1, p.2))} := by
  rcases p with ⟨x, y⟩
  simp only [incidentEdges, h, ↓reduceIte, orderedEdge]
  have h1 : y < y + 1 := by omega
  have h2 : ¬ (y < y - 1) := by omega
  simp [h1, h2]

lemma incidentEdges_odd (p : Point) (h : p.2 % 2 ≠ 0) :
    incidentEdges p =
      {((p.1, p.2 - 1), (p.1, p.2)),
       ((p.1, p.2), (p.1 - 1, p.2 + 1)),
       ((p.1, p.2), (p.1 + 1, p.2 + 1))} := by
  rcases p with ⟨x, y⟩
  simp only [incidentEdges, h, ↓reduceIte, orderedEdge]
  have h1 : y + -1 = y - 1 := by omega
  have h2 : y < y + 1 := by omega
  have h3 : ¬ (y < y - 1) := by omega
  simp [h1, h2, h3]

lemma endpoint_of_mem_incidentEdges {p : Point} {e : Edge} (h : e ∈ incidentEdges p) :
    p = e.1 ∨ p = e.2 := by
  by_cases hp : p.2 % 2 = 0
  · rw [incidentEdges_even p hp] at h
    rcases p with ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp
  · rw [incidentEdges_odd p hp] at h
    rcases p with ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp

lemma isHexEdge_of_mem_incidentEdges {p : Point} {e : Edge} (h : e ∈ incidentEdges p) :
    IsHexEdge e := by
  by_cases hp : p.2 % 2 = 0
  · rw [incidentEdges_even p hp] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [IsHexEdge] <;> omega
  · rw [incidentEdges_odd p hp] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [IsHexEdge] <;> omega

lemma mem_grow_iff (allowed : Edge → Bool) (picks : Finset Edge) (e : Edge) :
    e ∈ grow allowed picks ↔
      e ∈ picks ∨ (allowed e = true ∧ ∃ p, (incidentEdges p ∩ picks).card = 1 ∧ e ∈ incidentEdges p) := by
  unfold grow
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (he | ⟨p, ⟨_, hcard⟩, hin, hall⟩)
    · exact Or.inl he
    · exact Or.inr ⟨hall, p, hcard, hin⟩
  · rintro (he | ⟨hall, p, hcard, hin⟩)
    · exact Or.inl he
    · right
      have hne : (incidentEdges p ∩ picks).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨e', he'⟩
      rw [Finset.mem_inter] at he'
      refine ⟨p, ⟨⟨e', he'.2, endpoint_of_mem_incidentEdges he'.1⟩, hcard⟩, hin, hall⟩

lemma P_mono (k : ℕ) : P k ⊆ P (k + 1) := by
  cases k with
  | zero => simp [P, toothpicks]
  | succ k =>
    intro e he
    change e ∈ grow (fun _ => true) (P (k + 1))
    rw [mem_grow_iff]
    exact Or.inl he

lemma P_mono_le {a b : ℕ} (h : a ≤ b) : P a ⊆ P b := by
  induction b, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ b _ ih => exact Finset.Subset.trans ih (P_mono b)

lemma isHexEdge_P (k : ℕ) {e : Edge} (he : e ∈ P k) : IsHexEdge e := by
  induction k generalizing e with
  | zero => simp [P, toothpicks] at he
  | succ k ih =>
    cases k with
    | zero =>
      simp only [P, toothpicks, Finset.mem_singleton] at he
      subst he; simp [IsHexEdge]
    | succ k =>
      change e ∈ grow (fun _ => true) (P (k + 1)) at he
      rw [mem_grow_iff] at he
      rcases he with he | ⟨_, p, _, hin⟩
      · exact ih he
      · exact isHexEdge_of_mem_incidentEdges hin

lemma incidentEdges_image_rxE (p : Point) :
    (incidentEdges p).image rxE = incidentEdges (rxP p) := by
  by_cases hp : p.2 % 2 = 0
  · have hp' : (rxP p).2 % 2 = 0 := by simpa [rxP] using hp
    rw [incidentEdges_even p hp, incidentEdges_even (rxP p) hp']
    ext e
    rcases p with ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, rxP, rxE]
    constructor
    · rintro ⟨e', rfl | rfl | rfl, rfl⟩
      · left; simp
      · right; right; simp; omega
      · right; left; simp; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨((x, y), (x, y + 1)), Or.inl rfl, by simp⟩
      · exact ⟨((x + 1, y - 1), (x, y)), Or.inr (Or.inr rfl), by simp; omega⟩
      · exact ⟨((x - 1, y - 1), (x, y)), Or.inr (Or.inl rfl), by simp; omega⟩
  · have hp' : (rxP p).2 % 2 ≠ 0 := by simpa [rxP] using hp
    rw [incidentEdges_odd p hp, incidentEdges_odd (rxP p) hp']
    ext e
    rcases p with ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, rxP, rxE]
    constructor
    · rintro ⟨e', rfl | rfl | rfl, rfl⟩
      · left; simp
      · right; right; simp; omega
      · right; left; simp; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨((x, y - 1), (x, y)), Or.inl rfl, by simp⟩
      · exact ⟨((x, y), (x + 1, y + 1)), Or.inr (Or.inr rfl), by simp; omega⟩
      · exact ⟨((x, y), (x - 1, y + 1)), Or.inr (Or.inl rfl), by simp; omega⟩

lemma incidentEdges_image_ryE (p : Point) :
    (incidentEdges p).image ryE = incidentEdges (ryP p) := by
  by_cases hp : p.2 % 2 = 0
  · have hp' : (ryP p).2 % 2 ≠ 0 := by simp [ryP]; omega
    rw [incidentEdges_even p hp, incidentEdges_odd (ryP p) hp']
    ext e
    rcases p with ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, ryP, ryE]
    constructor
    · rintro ⟨e', rfl | rfl | rfl, rfl⟩
      · left; simp
      · right; left; simp; omega
      · right; right; simp; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨((x, y), (x, y + 1)), Or.inl rfl, by simp⟩
      · exact ⟨((x - 1, y - 1), (x, y)), Or.inr (Or.inl rfl), by simp; omega⟩
      · exact ⟨((x + 1, y - 1), (x, y)), Or.inr (Or.inr rfl), by simp; omega⟩
  · have hp' : (ryP p).2 % 2 = 0 := by simp [ryP]; omega
    rw [incidentEdges_odd p hp, incidentEdges_even (ryP p) hp']
    ext e
    rcases p with ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, ryP, ryE]
    constructor
    · rintro ⟨e', rfl | rfl | rfl, rfl⟩
      · left; simp; omega
      · right; left; simp
      · right; right; simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨((x, y - 1), (x, y)), Or.inl rfl, by simp; omega⟩
      · exact ⟨((x, y), (x - 1, y + 1)), Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨((x, y), (x + 1, y + 1)), Or.inr (Or.inr rfl), by simp⟩

lemma rxE_mem_incidentEdges {p : Point} {e : Edge} :
    rxE e ∈ incidentEdges (rxP p) ↔ e ∈ incidentEdges p := by
  rw [← incidentEdges_image_rxE, Finset.mem_image]
  constructor
  · rintro ⟨e', he', h⟩
    have := rxE_injective h
    simpa [this] using he'
  · intro he
    exact ⟨e, he, rfl⟩

lemma ryE_mem_incidentEdges {p : Point} {e : Edge} :
    ryE e ∈ incidentEdges (ryP p) ↔ e ∈ incidentEdges p := by
  rw [← incidentEdges_image_ryE, Finset.mem_image]
  constructor
  · rintro ⟨e', he', h⟩
    have := ryE_injective h
    simpa [this] using he'
  · intro he
    exact ⟨e, he, rfl⟩

lemma deg_rx_eq {S : Finset Edge} (hS : ∀ e, rxE e ∈ S ↔ e ∈ S) (p : Point) :
    (incidentEdges (rxP p) ∩ S).card = (incidentEdges p ∩ S).card := by
  have h : (incidentEdges p ∩ S).image rxE = incidentEdges (rxP p) ∩ S := by
    ext e
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
      exact ⟨rxE_mem_incidentEdges.mpr h1, (hS e').mpr h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨rxE e, ⟨?_, (hS e).mpr h2⟩, rxE_invol e⟩
      rw [← rxE_mem_incidentEdges, rxE_invol]
      exact h1
  rw [← h, Finset.card_image_of_injective _ rxE_injective]

lemma deg_ry_eq {S : Finset Edge} (hS : ∀ e, ryE e ∈ S ↔ e ∈ S) (p : Point) :
    (incidentEdges (ryP p) ∩ S).card = (incidentEdges p ∩ S).card := by
  have h : (incidentEdges p ∩ S).image ryE = incidentEdges (ryP p) ∩ S := by
    ext e
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
      exact ⟨ryE_mem_incidentEdges.mpr h1, (hS e').mpr h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨ryE e, ⟨?_, (hS e).mpr h2⟩, ryE_invol e⟩
      rw [← ryE_mem_incidentEdges, ryE_invol]
      exact h1
  rw [← h, Finset.card_image_of_injective _ ryE_injective]

lemma P_rx_symm (k : ℕ) (e : Edge) : rxE e ∈ P k ↔ e ∈ P k := by
  induction k generalizing e with
  | zero => simp [P, toothpicks]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [P, toothpicks, Finset.mem_singleton]
      constructor <;> intro h
      · have := congrArg rxE h
        rw [rxE_invol] at this
        simpa [rxE] using this
      · subst h; simp [rxE]
    | succ k =>
      change rxE e ∈ grow (fun _ => true) (P (k + 1)) ↔ e ∈ grow (fun _ => true) (P (k + 1))
      rw [mem_grow_iff, mem_grow_iff]
      simp only [true_and, ih]
      constructor
      · rintro (h | ⟨p, hcard, hin⟩)
        · exact Or.inl h
        · right
          refine ⟨rxP p, ?_, ?_⟩
          · rw [deg_rx_eq ih]; exact hcard
          · rw [← rxE_mem_incidentEdges, rxP_invol]; exact hin
      · rintro (h | ⟨p, hcard, hin⟩)
        · exact Or.inl h
        · right
          refine ⟨rxP p, ?_, ?_⟩
          · rw [deg_rx_eq ih]; exact hcard
          · exact rxE_mem_incidentEdges.mpr hin

lemma P_ry_symm (k : ℕ) (e : Edge) : ryE e ∈ P k ↔ e ∈ P k := by
  induction k generalizing e with
  | zero => simp [P, toothpicks]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [P, toothpicks, Finset.mem_singleton]
      constructor <;> intro h
      · have := congrArg ryE h
        rw [ryE_invol] at this
        simpa [ryE] using this
      · subst h; simp [ryE]
    | succ k =>
      change ryE e ∈ grow (fun _ => true) (P (k + 1)) ↔ e ∈ grow (fun _ => true) (P (k + 1))
      rw [mem_grow_iff, mem_grow_iff]
      simp only [true_and, ih]
      constructor
      · rintro (h | ⟨p, hcard, hin⟩)
        · exact Or.inl h
        · right
          refine ⟨ryP p, ?_, ?_⟩
          · rw [deg_ry_eq ih]; exact hcard
          · rw [← ryE_mem_incidentEdges, ryP_invol]; exact hin
      · rintro (h | ⟨p, hcard, hin⟩)
        · exact Or.inl h
        · right
          refine ⟨ryP p, ?_, ?_⟩
          · rw [deg_ry_eq ih]; exact hcard
          · exact ryE_mem_incidentEdges.mpr hin

lemma P_two_eq :
    P 2 = {((0, 0), (0, 1)), ((0, 1), (-1, 2)), ((0, 1), (1, 2)),
           ((-1, -1), (0, 0)), ((1, -1), (0, 0))} := by
  decide

lemma P_two_filter_inQuadrant :
    (P 2).filter (fun e => inQuadrant e = true) = {((0, 1), (1, 2))} := by
  rw [P_two_eq]; decide

lemma incident_origin_subset_P (k : ℕ) (hk : 2 ≤ k) :
    incidentEdges (0, 0) ⊆ P k ∧ incidentEdges (0, 1) ⊆ P k := by
  have h2 : incidentEdges (0, 0) ⊆ P 2 ∧ incidentEdges (0, 1) ⊆ P 2 := by
    rw [P_two_eq]; decide
  exact ⟨Finset.Subset.trans h2.1 (P_mono_le hk), Finset.Subset.trans h2.2 (P_mono_le hk)⟩

lemma deg_origin_eq_three (k : ℕ) (hk : 2 ≤ k) :
    (incidentEdges (0, 0) ∩ P k).card = 3 ∧ (incidentEdges (0, 1) ∩ P k).card = 3 := by
  have hsub := incident_origin_subset_P k hk
  rw [Finset.inter_eq_left.mpr hsub.1, Finset.inter_eq_left.mpr hsub.2]
  decide

lemma no_free_y_axis_of_no_vert {S : Finset Edge}
    (hS_rx : ∀ e, rxE e ∈ S ↔ e ∈ S)
    (hdeg0 : (incidentEdges (0, 0) ∩ S).card = 3)
    (hdeg1 : (incidentEdges (0, 1) ∩ S).card = 3)
    (hvert : ∀ e ∈ S, e.1.1 = 0 ∧ e.2.1 = 0 → e = ((0, 0), (0, 1)))
    (y : ℤ) :
    (incidentEdges (0, y) ∩ S).card ≠ 1 := by
  by_cases hy0 : y = 0
  · subst hy0; omega
  by_cases hy1 : y = 1
  · subst hy1; omega
  by_cases hpar : y % 2 = 0
  · have hinc := incidentEdges_even (0, y) hpar
    set eV : Edge := ((0, y), (0, y + 1))
    set eL : Edge := ((-1, y - 1), (0, y))
    set eR : Edge := ((1, y - 1), (0, y))
    have heV : eV ∉ S := by
      intro hmem
      have heq := hvert eV hmem ⟨rfl, rfl⟩
      have : y = 0 := by
        have := congrArg (fun e : Edge => e.1.2) heq
        simpa [eV] using this
      exact hy0 this
    have hrx : rxE eL = eR := by simp [rxE, eL, eR]
    have hne : eL ≠ eR := by
      intro h
      have := congrArg (fun e : Edge => e.1.1) h
      simp [eL, eR] at this
    by_cases hL : eL ∈ S
    · have hR : eR ∈ S := by rw [← hrx]; exact (hS_rx eL).mpr hL
      have hinter : incidentEdges (0, y) ∩ S = {eL, eR} := by
        ext e
        rw [Finset.mem_inter, hinc]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hm⟩
          · exact absurd hm heV
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hL⟩
          · exact ⟨Or.inr (Or.inr rfl), hR⟩
      rw [hinter, Finset.card_pair hne]; omega
    · have hR : eR ∉ S := by
        intro hmem; apply hL; rw [← hS_rx, hrx]; exact hmem
      have hinter : incidentEdges (0, y) ∩ S = ∅ := by
        ext e
        rw [Finset.mem_inter, hinc]
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl)
        · exact heV
        · exact hL
        · exact hR
      rw [hinter, Finset.card_empty]; omega
  · have hinc := incidentEdges_odd (0, y) hpar
    set eV : Edge := ((0, y - 1), (0, y))
    set eL : Edge := ((0, y), (-1, y + 1))
    set eR : Edge := ((0, y), (1, y + 1))
    have heV : eV ∉ S := by
      intro hmem
      have heq := hvert eV hmem ⟨rfl, rfl⟩
      have : y = 1 := by
        have := congrArg (fun e : Edge => e.2.2) heq
        simpa [eV] using this
      exact hy1 this
    have hrx : rxE eL = eR := by simp [rxE, eL, eR]
    have hne : eL ≠ eR := by
      intro h
      have := congrArg (fun e : Edge => e.2.1) h
      simp [eL, eR] at this
    by_cases hL : eL ∈ S
    · have hR : eR ∈ S := by rw [← hrx]; exact (hS_rx eL).mpr hL
      have hinter : incidentEdges (0, y) ∩ S = {eL, eR} := by
        ext e
        rw [Finset.mem_inter, hinc]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hm⟩
          · exact absurd hm heV
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hL⟩
          · exact ⟨Or.inr (Or.inr rfl), hR⟩
      rw [hinter, Finset.card_pair hne]; omega
    · have hR : eR ∉ S := by
        intro hmem; apply hL; rw [← hS_rx, hrx]; exact hmem
      have hinter : incidentEdges (0, y) ∩ S = ∅ := by
        ext e
        rw [Finset.mem_inter, hinc]
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl)
        · exact heV
        · exact hL
        · exact hR
      rw [hinter, Finset.card_empty]; omega

lemma only_origin_vert_on_y_axis (k : ℕ) (e : Edge) (he : e ∈ P k)
    (hx : e.1.1 = 0 ∧ e.2.1 = 0) : e = ((0, 0), (0, 1)) := by
  induction k generalizing e with
  | zero => simp [P, toothpicks] at he
  | succ k ih =>
    cases k with
    | zero =>
      simp only [P, toothpicks, Finset.mem_singleton] at he
      exact he
    | succ k =>
      cases k with
      | zero =>
        rw [P_two_eq] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> simp at hx ⊢
      | succ k =>
        change e ∈ grow (fun _ => true) (P (k + 2)) at he
        rw [mem_grow_iff] at he
        rcases he with he | ⟨_, p, hcard, hin⟩
        · exact ih e he hx
        · have hp : p.1 = 0 := by
            rcases endpoint_of_mem_incidentEdges hin with rfl | rfl
            · exact hx.1
            · exact hx.2
          have hdeg := deg_origin_eq_three (k + 2) (by omega)
          have hnf := no_free_y_axis_of_no_vert (P_rx_symm (k + 2)) hdeg.1 hdeg.2
            (fun e' he' hx' => ih e' he' hx') p.2
          have hpeq : p = (0, p.2) := by rcases p with ⟨x, y⟩; simp at hp; subst hp; rfl
          rw [← hpeq] at hnf
          exact absurd hcard hnf

lemma no_free_y_axis (k : ℕ) (hk : 2 ≤ k) (y : ℤ) :
    (incidentEdges (0, y) ∩ P k).card ≠ 1 := by
  have hdeg := deg_origin_eq_three k hk
  exact no_free_y_axis_of_no_vert (P_rx_symm k) hdeg.1 hdeg.2
    (fun e he hx => only_origin_vert_on_y_axis k e he hx) y

lemma inQuadrant_of_interior {p : Point} {e : Edge}
    (hx : 1 ≤ p.1) (hy : 1 ≤ p.2) (he : e ∈ incidentEdges p) :
    inQuadrant e = true := by
  by_cases hpar : p.2 % 2 = 0
  · rw [incidentEdges_even p hpar] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [inQuadrant] <;> omega
  · rw [incidentEdges_odd p hpar] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [inQuadrant] <;> omega

lemma inQuadrant_y_axis_unique {p : Point} {e1 e2 : Edge}
    (hx : p.1 = 0) (h1 : e1 ∈ incidentEdges p) (h2 : e2 ∈ incidentEdges p)
    (hq1 : inQuadrant e1 = true) (hq2 : inQuadrant e2 = true) : e1 = e2 := by
  by_cases hpar : p.2 % 2 = 0
  · rw [incidentEdges_even p hpar] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> simp [inQuadrant, hx] at hq1
    rcases h2 with rfl | rfl | rfl <;> simp [inQuadrant, hx] at hq2
    rfl
  · rw [incidentEdges_odd p hpar] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> simp [inQuadrant, hx] at hq1
    rcases h2 with rfl | rfl | rfl <;> simp [inQuadrant, hx] at hq2
    rfl

lemma inQuadrant_x_axis_eq {p : Point} {e : Edge}
    (hy : p.2 = 0) (he : e ∈ incidentEdges p) (hq : inQuadrant e = true) :
    e = ((p.1, 0), (p.1, 1)) := by
  have hpar : p.2 % 2 = 0 := by omega
  rw [incidentEdges_even p hpar] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [inQuadrant, hy] at hq ⊢

lemma Q_eq_P_filter (n : ℕ) :
    Q n = (P (n + 1)).filter (fun e => inQuadrant e = true) := by
  induction n with
  | zero =>
    decide
  | succ n ih =>
    cases n with
    | zero =>
      simpa [Q, toothpicks] using P_two_filter_inQuadrant.symm
    | succ n =>
      change grow inQuadrant (Q (n + 1)) =
        (grow (fun _ => true) (P (n + 2))).filter (fun e => inQuadrant e = true)
      rw [ih]
      set S := P (n + 2)
      ext e
      rw [Finset.mem_filter, mem_grow_iff, mem_grow_iff]
      simp only [Finset.mem_filter, true_and]
      by_cases hq : inQuadrant e = true
      · simp only [hq, true_and, and_true]
        by_cases heS : e ∈ S
        · simp [heS]
        · simp only [heS, false_or]
          constructor
          · rintro ⟨p, hcard, hin⟩
            have hp_ge : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
              simp only [inQuadrant, decide_eq_true_eq] at hq
              rcases endpoint_of_mem_incidentEdges hin with rfl | rfl <;> omega
            by_cases hpx : p.1 = 0
            · exfalso
              have hne : (incidentEdges p ∩ S.filter (fun e => inQuadrant e = true)).Nonempty :=
                Finset.card_pos.mp (by omega)
              rcases hne with ⟨e', he'⟩
              rw [Finset.mem_inter, Finset.mem_filter] at he'
              have heq := inQuadrant_y_axis_unique hpx he'.1 hin he'.2.2 hq
              exact heS (heq ▸ he'.2.1)
            · by_cases hpy : p.2 = 0
              · exfalso
                have hne : (incidentEdges p ∩ S.filter (fun e => inQuadrant e = true)).Nonempty :=
                  Finset.card_pos.mp (by omega)
                rcases hne with ⟨e', he'⟩
                rw [Finset.mem_inter, Finset.mem_filter] at he'
                have h1 := inQuadrant_x_axis_eq hpy he'.1 he'.2.2
                have h2 := inQuadrant_x_axis_eq hpy hin hq
                exact heS ((h1.trans h2.symm) ▸ he'.2.1)
              · refine ⟨p, ?_, hin⟩
                have hinter :
                    incidentEdges p ∩ S.filter (fun e => inQuadrant e = true) =
                    incidentEdges p ∩ S := by
                  ext e'
                  simp only [Finset.mem_inter, Finset.mem_filter]
                  constructor
                  · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
                  · rintro ⟨h1, h2⟩
                    exact ⟨h1, h2, inQuadrant_of_interior (by omega) (by omega) h1⟩
                rw [← hinter]; exact hcard
          · rintro ⟨p, hcard, hin⟩
            have hp_ge : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
              simp only [inQuadrant, decide_eq_true_eq] at hq
              rcases endpoint_of_mem_incidentEdges hin with rfl | rfl <;> omega
            by_cases hpx : p.1 = 0
            · exfalso
              have hnf := no_free_y_axis (n + 2) (by omega) p.2
              have hpeq : p = (0, p.2) := by rcases p with ⟨x, y⟩; simp at hpx; subst hpx; rfl
              rw [← hpeq] at hnf
              exact hnf hcard
            · by_cases hpy : p.2 = 0
              · have heq := inQuadrant_x_axis_eq hpy hin hq
                set q : Point := (p.1, 1)
                have hq_ry : q = ryP p := by simp [q, ryP, hpy]
                have hcard_q : (incidentEdges q ∩ S).card = 1 := by
                  rw [hq_ry, deg_ry_eq (P_ry_symm (n + 2))]; exact hcard
                have hin_q : e ∈ incidentEdges q := by
                  rw [heq, incidentEdges_odd q (by simp [q])]
                  simp [q]
                have hinter :
                    incidentEdges q ∩ S.filter (fun e => inQuadrant e = true) =
                    incidentEdges q ∩ S := by
                  ext e'
                  simp only [Finset.mem_inter, Finset.mem_filter]
                  constructor
                  · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
                  · rintro ⟨h1, h2⟩
                    exact ⟨h1, h2, inQuadrant_of_interior (by simp [q]; omega) (by simp [q]) h1⟩
                exact ⟨q, by rw [hinter]; exact hcard_q, hin_q⟩
              · refine ⟨p, ?_, hin⟩
                have hinter :
                    incidentEdges p ∩ S.filter (fun e => inQuadrant e = true) =
                    incidentEdges p ∩ S := by
                  ext e'
                  simp only [Finset.mem_inter, Finset.mem_filter]
                  constructor
                  · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
                  · rintro ⟨h1, h2⟩
                    exact ⟨h1, h2, inQuadrant_of_interior (by omega) (by omega) h1⟩
                rw [hinter]; exact hcard
      · simp [hq]

lemma inQuadrant_iff_of_isHexEdge {e : Edge} (he : IsHexEdge e) :
    inQuadrant e = true ↔ 0 ≤ e.1.2 ∧ 0 < e.1.1 + e.2.1 := by
  simp only [inQuadrant, decide_eq_true_eq]
  rcases he with ⟨hy, ⟨_, hx⟩ | ⟨_, hx | hx⟩⟩ <;> omega

lemma counting_identity (n : ℕ) :
    4 * (Q n).card + 2 =
      (P (n + 1)).card + ((P (n + 1)).filter (fun e => e.1.2 = 0)).card := by
  rw [Q_eq_P_filter]
  set S := P (n + 1)
  have hhex : ∀ e ∈ S, IsHexEdge e := fun e he => isHexEdge_P (n + 1) he
  have hrx : ∀ e, rxE e ∈ S ↔ e ∈ S := P_rx_symm (n + 1)
  have hry : ∀ e, ryE e ∈ S ↔ e ∈ S := P_ry_symm (n + 1)
  have horig : ((0, 0), (0, 1)) ∈ S := P_mono_le (Nat.succ_pos n) (by simp [P, toothpicks])
  have hvert : ∀ e ∈ S, e.1.1 = 0 ∧ e.2.1 = 0 → e = ((0, 0), (0, 1)) :=
    fun e he hx => only_origin_vert_on_y_axis (n + 1) e he hx
  have hsum_zero : ∀ e ∈ S, e.1.1 + e.2.1 = 0 → e = ((0, 0), (0, 1)) := by
    intro e he hs
    have hh := hhex e he
    have hx : e.1.1 = 0 ∧ e.2.1 = 0 := by
      rcases hh with ⟨_, ⟨_, hx⟩ | ⟨_, hx | hx⟩⟩ <;> omega
    exact hvert e he hx
  set Sy0 := S.filter (fun e => e.1.2 = 0)
  set Sypos := S.filter (fun e => 1 ≤ e.1.2)
  set Syneg := S.filter (fun e => e.1.2 ≤ -1)
  set Sc := S.filter (fun e => e.1.2 = 0 ∧ 0 < e.1.1)
  set Sc' := S.filter (fun e => e.1.2 = 0 ∧ e.1.1 < 0)
  set Sd := S.filter (fun e => 1 ≤ e.1.2 ∧ 0 < e.1.1 + e.2.1)
  set Sd' := S.filter (fun e => 1 ≤ e.1.2 ∧ e.1.1 + e.2.1 < 0)
  have hS_split : S.card = Sy0.card + Sypos.card + Syneg.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun e => e.1.2 = 0)
    have h2 := Finset.card_filter_add_card_filter_not (s := S.filter (fun e => ¬ e.1.2 = 0))
      (p := fun e => 1 ≤ e.1.2)
    have heqp : (S.filter (fun e => ¬ e.1.2 = 0)).filter (fun e => 1 ≤ e.1.2) = Sypos := by
      ext e; simp only [Sypos, Finset.mem_filter]
      exact ⟨fun ⟨⟨hm, _⟩, hy⟩ => ⟨hm, hy⟩, fun ⟨hm, hy⟩ => ⟨⟨hm, by omega⟩, hy⟩⟩
    have heqn : (S.filter (fun e => ¬ e.1.2 = 0)).filter (fun e => ¬ 1 ≤ e.1.2) = Syneg := by
      ext e; simp only [Syneg, Finset.mem_filter]
      exact ⟨fun ⟨⟨hm, hne⟩, hy⟩ => ⟨hm, by omega⟩, fun ⟨hm, hy⟩ => ⟨⟨hm, by omega⟩, by omega⟩⟩
    change Sy0.card + (S.filter (fun e => ¬ e.1.2 = 0)).card = S.card at h1
    rw [heqp, heqn] at h2
    omega
  have hSy_eq : Syneg.card = Sypos.card := by
    have himg : Sypos.image ryE = Syneg := by
      ext e
      simp only [Finset.mem_image, Sypos, Syneg, Finset.mem_filter]
      constructor
      · rintro ⟨e', ⟨hm, hy⟩, rfl⟩
        have hy2 := (hhex e' hm).1
        refine ⟨(hry e').mpr hm, ?_⟩
        simp only [ryE]; omega
      · rintro ⟨hm, hy⟩
        have hy2 := (hhex e hm).1
        refine ⟨ryE e, ⟨(hry e).mpr hm, ?_⟩, ryE_invol e⟩
        simp only [ryE]; omega
    rw [← himg, Finset.card_image_of_injective _ ryE_injective]
  have hSypos_split : Sypos.card = Sd.card + Sd'.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Sypos) (p := fun e => 0 < e.1.1 + e.2.1)
    have heq1 : Sypos.filter (fun e => 0 < e.1.1 + e.2.1) = Sd := by
      ext e; simp [Sypos, Sd, and_assoc]
    have heq2 : Sypos.filter (fun e => ¬ 0 < e.1.1 + e.2.1) = Sd' := by
      ext e
      simp only [Sypos, Sd', Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, hy⟩, hle⟩
        refine ⟨hm, hy, ?_⟩
        by_contra hlt
        have hzero : e.1.1 + e.2.1 = 0 := by omega
        have heq := hsum_zero e hm hzero
        subst heq; simp at hy
      · rintro ⟨hm, hy, hlt⟩
        exact ⟨⟨hm, hy⟩, by omega⟩
    rw [heq1, heq2] at h1
    omega
  have hSd_eq : Sd'.card = Sd.card := by
    have himg : Sd.image rxE = Sd' := by
      ext e
      simp only [Finset.mem_image, Sd, Sd', Finset.mem_filter]
      constructor
      · rintro ⟨e', ⟨hm, hy, hx⟩, rfl⟩
        exact ⟨(hrx e').mpr hm, by simp [rxE]; omega, by simp [rxE]; omega⟩
      · rintro ⟨hm, hy, hx⟩
        exact ⟨rxE e, ⟨(hrx e).mpr hm, by simp [rxE]; omega, by simp [rxE]; omega⟩, rxE_invol e⟩
    rw [← himg, Finset.card_image_of_injective _ rxE_injective]
  have hSy0_split : Sy0.card = 1 + Sc.card + Sc'.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Sy0) (p := fun e => e.1.1 = 0)
    have h2 := Finset.card_filter_add_card_filter_not (s := Sy0.filter (fun e => ¬ e.1.1 = 0))
      (p := fun e => 0 < e.1.1)
    have heq0 : Sy0.filter (fun e => e.1.1 = 0) = {((0, 0), (0, 1))} := by
      ext e
      simp only [Sy0, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hm, hy0⟩, hx0⟩
        have hh := hhex e hm
        have hx2 : e.2.1 = 0 := by
          rcases hh with ⟨_, ⟨_, hx⟩ | ⟨hy1, _⟩⟩ <;> omega
        exact hvert e hm ⟨hx0, hx2⟩
      · rintro rfl
        exact ⟨⟨horig, rfl⟩, rfl⟩
    have heqp : (Sy0.filter (fun e => ¬ e.1.1 = 0)).filter (fun e => 0 < e.1.1) = Sc := by
      ext e; simp only [Sy0, Sc, Finset.mem_filter]
      exact ⟨fun ⟨⟨⟨hm, hy0⟩, _⟩, hx⟩ => ⟨hm, hy0, hx⟩, fun ⟨hm, hy0, hx⟩ => ⟨⟨⟨hm, hy0⟩, by omega⟩, hx⟩⟩
    have heqn : (Sy0.filter (fun e => ¬ e.1.1 = 0)).filter (fun e => ¬ 0 < e.1.1) = Sc' := by
      ext e; simp only [Sy0, Sc', Finset.mem_filter]
      exact ⟨fun ⟨⟨⟨hm, hy0⟩, hne⟩, hx⟩ => ⟨hm, hy0, by omega⟩, fun ⟨hm, hy0, hx⟩ => ⟨⟨⟨hm, hy0⟩, by omega⟩, by omega⟩⟩
    rw [heq0, Finset.card_singleton] at h1
    rw [heqp, heqn] at h2
    omega
  have hSc_eq : Sc'.card = Sc.card := by
    have himg : Sc.image rxE = Sc' := by
      ext e
      simp only [Finset.mem_image, Sc, Sc', Finset.mem_filter]
      constructor
      · rintro ⟨e', ⟨hm, hy, hx⟩, rfl⟩
        exact ⟨(hrx e').mpr hm, by simp [rxE]; omega, by simp [rxE]; omega⟩
      · rintro ⟨hm, hy, hx⟩
        exact ⟨rxE e, ⟨(hrx e).mpr hm, by simp [rxE]; omega, by simp [rxE]; omega⟩, rxE_invol e⟩
    rw [← himg, Finset.card_image_of_injective _ rxE_injective]
  have hQ_split : (S.filter (fun e => inQuadrant e = true)).card = Sc.card + Sd.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S.filter (fun e => inQuadrant e = true))
      (p := fun e => e.1.2 = 0)
    have heq1 : (S.filter (fun e => inQuadrant e = true)).filter (fun e => e.1.2 = 0) = Sc := by
      ext e
      simp only [Sc, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, hq⟩, hy0⟩
        have hh := hhex e hm
        rw [inQuadrant_iff_of_isHexEdge hh] at hq
        have hx : e.2.1 = e.1.1 := by
          rcases hh with ⟨_, ⟨_, hx⟩ | ⟨hy1, _⟩⟩ <;> omega
        exact ⟨hm, hy0, by omega⟩
      · rintro ⟨hm, hy0, hxpos⟩
        have hh := hhex e hm
        have hx : e.2.1 = e.1.1 := by
          rcases hh with ⟨_, ⟨_, hx⟩ | ⟨hy1, _⟩⟩ <;> omega
        exact ⟨⟨hm, (inQuadrant_iff_of_isHexEdge hh).mpr ⟨by omega, by omega⟩⟩, hy0⟩
    have heq2 : (S.filter (fun e => inQuadrant e = true)).filter (fun e => ¬ e.1.2 = 0) = Sd := by
      ext e
      simp only [Sd, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, hq⟩, hyne⟩
        have hh := hhex e hm
        rw [inQuadrant_iff_of_isHexEdge hh] at hq
        exact ⟨hm, by omega, hq.2⟩
      · rintro ⟨hm, hy1, hxpos⟩
        have hh := hhex e hm
        exact ⟨⟨hm, (inQuadrant_iff_of_isHexEdge hh).mpr ⟨by omega, hxpos⟩⟩, by omega⟩
    rw [heq1, heq2] at h1
    omega
  omega

def EvenComp (p : Point) : Prop := (p.1 + p.2 / 2) % 2 = 0

lemma evenComp_of_isHexEdge {e : Edge} (he : IsHexEdge e) :
    EvenComp e.1 ↔ EvenComp e.2 := by
  unfold EvenComp
  rcases he with ⟨hy, ⟨hy0, hx⟩ | ⟨hy1, hx | hx⟩⟩ <;> omega

lemma evenComp_P (k : ℕ) {e : Edge} (he : e ∈ P k) :
    EvenComp e.1 ∧ EvenComp e.2 := by
  induction k generalizing e with
  | zero => simp [P, toothpicks] at he
  | succ k ih =>
    cases k with
    | zero =>
      simp only [P, toothpicks, Finset.mem_singleton] at he
      subst he; simp [EvenComp]
    | succ k =>
      change e ∈ grow (fun _ => true) (P (k + 1)) at he
      rw [mem_grow_iff] at he
      rcases he with he | ⟨_, p, hcard, hin⟩
      · exact ih he
      · have hne : (incidentEdges p ∩ P (k + 1)).Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨e', he'⟩
        rw [Finset.mem_inter] at he'
        have hp' : EvenComp p := by
          have := ih he'.2
          rcases endpoint_of_mem_incidentEdges he'.1 with rfl | rfl
          · exact this.1
          · exact this.2
        have hh := isHexEdge_of_mem_incidentEdges hin
        have heq := evenComp_of_isHexEdge hh
        rcases endpoint_of_mem_incidentEdges hin with rfl | rfl
        · exact ⟨hp', heq.mp hp'⟩
        · exact ⟨heq.mpr hp', hp'⟩

lemma light_cone_P_succ (m : ℕ) {e : Edge} (he : e ∈ P (m + 1)) :
    e.1.1.natAbs ≤ m ∧ e.2.1.natAbs ≤ m ∧
      (e.1.1 = e.2.1 → e.1.1.natAbs ≤ m - 1) := by
  induction m generalizing e with
  | zero =>
    simp only [P, toothpicks, Finset.mem_singleton] at he
    subst he; simp
  | succ m ih =>
    change e ∈ grow (fun _ => true) (P (m + 1)) at he
    rw [mem_grow_iff] at he
    rcases he with he | ⟨_, p, hcard, hin⟩
    · have h := ih he
      exact ⟨by omega, by omega, fun hv => by have := h.2.2 hv; omega⟩
    · have hne : (incidentEdges p ∩ P (m + 1)).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨e', he'⟩
      rw [Finset.mem_inter] at he'
      have hp : p.1.natAbs ≤ m := by
        have h := ih he'.2
        rcases endpoint_of_mem_incidentEdges he'.1 with rfl | rfl
        · exact h.1
        · exact h.2.1
      have hh := isHexEdge_of_mem_incidentEdges hin
      rcases endpoint_of_mem_incidentEdges hin with rfl | rfl
      · rcases hh with ⟨_, ⟨_, hx⟩ | ⟨_, hx | hx⟩⟩ <;> refine ⟨by omega, by omega, fun hv => by omega⟩
      · rcases hh with ⟨_, ⟨_, hx⟩ | ⟨_, hx | hx⟩⟩ <;> refine ⟨by omega, by omega, fun hv => by omega⟩

lemma light_cone_P (k : ℕ) (hk : 1 ≤ k) {e : Edge} (he : e ∈ P k) :
    e.1.1.natAbs ≤ k - 1 ∧ e.2.1.natAbs ≤ k - 1 ∧
      (e.1.1 = e.2.1 → e.1.1.natAbs ≤ k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using light_cone_P_succ m he

lemma frontier_deg_one (k : ℕ) (hk : 2 ≤ k) (y : ℤ)
    (he0 : ∃ e ∈ P k, e ∈ incidentEdges ((k - 1 : ℤ), y)) :
    (incidentEdges ((k - 1 : ℤ), y) ∩ P k).card = 1 := by
  rcases he0 with ⟨e0, he0P, he0in⟩
  have huniq : ∀ e ∈ incidentEdges ((k - 1 : ℤ), y) ∩ P k, e = e0 := by
    have hleft : ∀ e ∈ incidentEdges ((k - 1 : ℤ), y) ∩ P k,
        e = (if y % 2 = 0 then (((k - 1 : ℤ) - 1, y - 1), ((k - 1 : ℤ), y))
             else (((k - 1 : ℤ), y), ((k - 1 : ℤ) - 1, y + 1))) := by
      intro e he
      rw [Finset.mem_inter] at he
      have hlc := light_cone_P k (by omega) he.2
      by_cases hpar : y % 2 = 0
      · simp only [hpar, ↓reduceIte]
        rw [incidentEdges_even ((k - 1 : ℤ), y) hpar] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he.1 with rfl | rfl | rfl
        · have hv := hlc.2.2 rfl; simp only at hv; omega
        · rfl
        · have h1 := hlc.1; simp only at h1; omega
      · simp only [hpar, ↓reduceIte]
        rw [incidentEdges_odd ((k - 1 : ℤ), y) hpar] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he.1 with rfl | rfl | rfl
        · have hv := hlc.2.2 rfl; simp only at hv; omega
        · rfl
        · have h2 := hlc.2.1; simp only at h2; omega
    intro e he
    rw [hleft e he, hleft e0 (Finset.mem_inter.mpr ⟨he0in, he0P⟩)]
  have hset : incidentEdges ((k - 1 : ℤ), y) ∩ P k = {e0} := by
    ext e
    simp only [Finset.mem_singleton]
    exact ⟨huniq e, fun h => h ▸ Finset.mem_inter.mpr ⟨he0in, he0P⟩⟩
  rw [hset, Finset.card_singleton]

lemma frontier_chain (m : ℕ) :
    (∃ e ∈ P (2 * m + 1), e ∈ incidentEdges ((2 * m : ℤ), 1)) ∧
    ((2 * (m : ℤ), 0), (2 * (m : ℤ), 1)) ∈ P (2 * m + 2) := by
  have hstep : ∀ m : ℕ,
      (∃ e ∈ P (2 * m + 1), e ∈ incidentEdges ((2 * m : ℤ), 1)) →
      ((2 * (m : ℤ), 0), (2 * (m : ℤ), 1)) ∈ P (2 * m + 2) ∧
      (∃ e ∈ P (2 * (m + 1) + 1), e ∈ incidentEdges ((2 * (m + 1) : ℤ), 1)) := by
    intro m hm
    have hdeg1 : (incidentEdges ((2 * m : ℤ), 1) ∩ P (2 * m + 1)).card = 1 := by
      cases m with
      | zero =>
        change (incidentEdges (0, 1) ∩ {((0, 0), (0, 1))}).card = 1
        decide
      | succ m =>
        have h := frontier_deg_one (2 * (m + 1) + 1) (by omega) 1
        have hcast : ((2 * (m + 1) + 1 : ℕ) - 1 : ℤ) = (2 * ((m + 1 : ℕ) : ℤ)) := by omega
        rw [hcast] at h
        exact h hm
    have hv_in : ((2 * (m : ℤ), 0), (2 * (m : ℤ), 1)) ∈ incidentEdges ((2 * m : ℤ), 1) := by
      rw [incidentEdges_odd ((2 * m : ℤ), 1) (by omega)]
      simp
    have hd_in : ((2 * (m : ℤ), 1), (2 * (m : ℤ) + 1, 2)) ∈ incidentEdges ((2 * m : ℤ), 1) := by
      rw [incidentEdges_odd ((2 * m : ℤ), 1) (by omega)]
      simp
    have hv_mem : ((2 * (m : ℤ), 0), (2 * (m : ℤ), 1)) ∈ P (2 * m + 2) := by
      change _ ∈ grow (fun _ => true) (P (2 * m + 1))
      rw [mem_grow_iff]
      exact Or.inr ⟨rfl, ((2 * m : ℤ), 1), hdeg1, hv_in⟩
    have hd_mem : ((2 * (m : ℤ), 1), (2 * (m : ℤ) + 1, 2)) ∈ P (2 * m + 2) := by
      change _ ∈ grow (fun _ => true) (P (2 * m + 1))
      rw [mem_grow_iff]
      exact Or.inr ⟨rfl, ((2 * m : ℤ), 1), hdeg1, hd_in⟩
    have hd_in2 : ((2 * (m : ℤ), 1), (2 * (m : ℤ) + 1, 2)) ∈
        incidentEdges ((2 * (m : ℤ) + 1), 2) := by
      rw [incidentEdges_even ((2 * (m : ℤ) + 1), 2) (by omega)]
      have h1 : 2 * (m : ℤ) + 1 - 1 = 2 * (m : ℤ) := by omega
      simp [h1]
    have hdeg2 : (incidentEdges ((2 * (m : ℤ) + 1), 2) ∩ P (2 * m + 2)).card = 1 := by
      have h := frontier_deg_one (2 * m + 2) (by omega) 2
      have hcast : ((2 * m + 2 : ℕ) - 1 : ℤ) = 2 * (m : ℤ) + 1 := by omega
      rw [hcast] at h
      exact h ⟨_, hd_mem, hd_in2⟩
    have hd2_in : ((2 * (m : ℤ) + 2, 1), (2 * (m : ℤ) + 1, 2)) ∈
        incidentEdges ((2 * (m : ℤ) + 1), 2) := by
      rw [incidentEdges_even ((2 * (m : ℤ) + 1), 2) (by omega)]
      have h1 : 2 * (m : ℤ) + 1 + 1 = 2 * (m : ℤ) + 2 := by omega
      simp [h1]
    have hd2_mem : ((2 * (m : ℤ) + 2, 1), (2 * (m : ℤ) + 1, 2)) ∈ P (2 * (m + 1) + 1) := by
      change _ ∈ grow (fun _ => true) (P (2 * m + 2))
      rw [mem_grow_iff]
      exact Or.inr ⟨rfl, ((2 * (m : ℤ) + 1), 2), hdeg2, hd2_in⟩
    have hd2_in3 : ((2 * (m : ℤ) + 2, 1), (2 * (m : ℤ) + 1, 2)) ∈
        incidentEdges ((2 * ((m + 1 : ℕ) : ℤ)), 1) := by
      rw [incidentEdges_odd ((2 * ((m + 1 : ℕ) : ℤ)), 1) (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right; left
      simp
      exact ⟨by omega, by omega⟩
    exact ⟨hv_mem, _, hd2_mem, hd2_in3⟩
  have hbase : ∃ e ∈ P 1, e ∈ incidentEdges ((0 : ℤ), 1) := by
    refine ⟨((0, 0), (0, 1)), by simp [P, toothpicks], ?_⟩
    rw [incidentEdges_odd (0, 1) (by omega)]
    simp
  have hfront : ∀ m : ℕ, ∃ e ∈ P (2 * m + 1), e ∈ incidentEdges ((2 * m : ℤ), 1) := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ m ih => exact (hstep m ih).2
  exact ⟨hfront m, (hstep m (hfront m)).1⟩

lemma y01_card (k : ℕ) (hk : 1 ≤ k) :
    ((P k).filter (fun e => e.1.2 = 0)).card = 2 * ((k - 2) / 2) + 1 := by
  set M : ℕ := (k - 2) / 2
  have hfilt :
      (P k).filter (fun e => e.1.2 = 0) =
      (Finset.range (2 * M + 1)).image
        (fun t : ℕ => ((2 * ((t : ℤ) - M), 0), (2 * ((t : ℤ) - M), 1))) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨heP, hy0⟩
      have hh := isHexEdge_P k heP
      have hev := (evenComp_P k heP).1
      have hlc := light_cone_P k hk heP
      have hx2 : e.2.1 = e.1.1 := by
        rcases hh with ⟨_, ⟨_, hx⟩ | ⟨hy1, _⟩⟩ <;> omega
      have hy2 : e.2.2 = 1 := by
        rcases hh with ⟨hy, _⟩; omega
      have hxev : e.1.1 % 2 = 0 := by
        unfold EvenComp at hev; rw [hy0] at hev; omega
      have hle : e.1.1.natAbs ≤ 2 * M := by
        have := hlc.2.2 hx2.symm; omega
      set m : ℤ := e.1.1 / 2
      have hm_eq : e.1.1 = 2 * m := by omega
      have hm_abs : m.natAbs ≤ M := by omega
      refine ⟨(m + M).toNat, by omega, ?_⟩
      rcases e with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
      simp only [Prod.mk.injEq] at hy0 hx2 hy2 hm_eq ⊢
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, rfl⟩
      set m : ℤ := (t : ℤ) - M
      set r : ℕ := m.natAbs
      have hr : r ≤ M := by omega
      by_cases hr0 : r = 0
      · have hm0 : m = 0 := by omega
        rw [hm0]
        simpa using P_mono_le hk (show ((0, 0), (0, 1)) ∈ P 1 by simp [P, toothpicks])
      · have hle : 2 * r + 2 ≤ k := by omega
        have hpos : ((2 * (r : ℤ), 0), (2 * (r : ℤ), 1)) ∈ P k :=
          P_mono_le hle (frontier_chain r).2
        by_cases hm : 0 ≤ m
        · have : m = (r : ℤ) := by omega
          simpa [this] using hpos
        · have : m = -(r : ℤ) := by omega
          have hneg : rxE ((2 * (r : ℤ), 0), (2 * (r : ℤ), 1)) ∈ P k :=
            (P_rx_symm k _).mpr hpos
          simpa [rxE, this] using hneg
  rw [hfilt, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  have := congrArg (fun e : Edge => e.1.1) hab
  simp only at this
  omega

lemma nat_identity (n : ℕ) :
    4 * a182838 n + 2 = a182840 (n + 1) + a267458 (n + 1) := by
  have h1 := counting_identity n
  have h2 := y01_card (n + 1) (Nat.succ_pos n)
  have h3 := a267458_eq (n + 1) (Nat.succ_pos n)
  change 4 * (Q n).card + 2 = (P (n + 1)).card + a267458 (n + 1)
  omega

end OMA.Proof_oeis_a182839

namespace A182839FromCumulative


theorem rule_correction
    (hrow : ∀ k : ℕ, 1 ≤ k → OMA.Proof_oeis_a182839.a267458 k = 2 * ((k - 2) / 2) + 1)
    (n : ℕ) (hn : 2 ≤ n) : OMA.Proof_oeis_a182839.a267458 (n + 1) = OMA.Proof_oeis_a182839.a267458 n + 2 * (n % 2) := by
  rw [hrow (n + 1) (by omega), hrow n (by omega)]
  omega

theorem from_cumulative
    (hcumulative : ∀ n : ℕ, 4 * OMA.S_oeis_a182839.a182838 n + 2 = OMA.S_oeis_a182839.a182840 (n + 1) + OMA.Proof_oeis_a182839.a267458 (n + 1))
    (hrow : ∀ k : ℕ, 1 ≤ k → OMA.Proof_oeis_a182839.a267458 k = 2 * ((k - 2) / 2) + 1) :
    type_of% @OMA.S_oeis_a182839.main := by
  intro n hn
  have hnext := hcumulative n
  have hprev := hcumulative (n - 1)
  rw [show n - 1 + 1 = n by omega] at hprev
  have hdelta := rule_correction hrow n hn
  have h : 4 * OMA.S_oeis_a182839.a182838 n + OMA.S_oeis_a182839.a182840 n = 4 * OMA.S_oeis_a182839.a182838 (n - 1) + OMA.S_oeis_a182839.a182840 (n + 1) + 2 * (n % 2) := by
    omega
  have hq : 4 * (OMA.S_oeis_a182839.a182838 n : ℚ) + OMA.S_oeis_a182839.a182840 n =
      4 * (OMA.S_oeis_a182839.a182838 (n - 1) : ℚ) + OMA.S_oeis_a182839.a182840 (n + 1) + 2 * ((n % 2 : ℕ) : ℚ) := by
    exact_mod_cast h
  simp only [OMA.S_oeis_a182839.a182839, OMA.S_oeis_a182839.a182841,
    OMA.S_oeis_a182839.a010673]
  rw [show n + 1 - 1 = n by omega]
  push_cast
  linarith

end A182839FromCumulative

theorem OMA.solution : type_of% @OMA.S_oeis_a182839.main :=
  A182839FromCumulative.from_cumulative OMA.Proof_oeis_a182839.nat_identity
    OMA.Proof_oeis_a182839.a267458_eq

