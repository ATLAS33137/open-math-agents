import Mathlib.NumberTheory.SumFourSquares
import A395008UniformTraces
import A395008OddThrough251
import A395008LargeOddRange

namespace A395008HurwitzPrime
open A395008HeckeBound A395008HurwitzShell A395008UniformTraces A395008CubicProjection
open A395008Moment A395008TwentyFive

theorem positive (p : Nat) : 0 < (quaternions p).length := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  let q := Q.mk (a : Int) (b : Int) (c : Int) (d : Int) 0
  have hq : q ∈ quaternions p := by
    apply membership.mpr
    refine ⟨Or.inl rfl,?_⟩
    have hz := congrArg (fun k : Nat => (k : Int)) h
    simpa [q,qnorm] using hz
  exact List.length_pos_of_mem hq

def DegreeFourBound (p : Nat) : Prop :=
  (p+1)^2*(A395008UniformTraces.trace fourth p).natAbs^2 ≤
    4*p*(3*(quaternions p).length*p^4)^2

def DegreeSixBound (p : Nat) : Prop :=
  (p+1)^2*(A395008UniformTraces.trace sixth p).natAbs^2 ≤
    4*p*(30*(quaternions p).length*p^6)^2

/-- Raw Hurwitz normalization of the level-two Fourier coefficients.
The scalar factors 72 and 720 include the three axes and 24 units. -/
theorem estimates_of_newforms {p : Nat} (count : (quaternions p).length=24*(p+1))
    (a b : Int) (t4 : A395008UniformTraces.trace fourth p = -72*a)
    (t6 : A395008UniformTraces.trace sixth p=720*b)
    (deligne10 : a.natAbs^2 ≤ 4*p^9) (deligne14 : b.natAbs^2 ≤ 4*p^13) :
    DegreeFourBound p ∧ DegreeSixBound p := by
  constructor
  · have h := spectralBound (p := p) (l := 4) (value := (-3 : Int)) (coefficient := a)
        (raw := A395008UniformTraces.trace fourth p) (by rw [t4]; ring) deligne10
    unfold DegreeFourBound
    rw [count]
    change (p+1)^2*(A395008UniformTraces.trace fourth p).natAbs^2 ≤ 4*p*(24*(p+1)*p^4*3)^2 at h
    convert h using 1
    ring
  · have h := spectralBound (p := p) (l := 6) (value := (30 : Int)) (coefficient := b)
        (raw := A395008UniformTraces.trace sixth p) (by rw [t6]; ring) deligne14
    unfold DegreeSixBound
    rw [count]
    change (p+1)^2*(A395008UniformTraces.trace sixth p).natAbs^2 ≤ 4*p*(24*(p+1)*p^6*30)^2 at h
    convert h using 1
    ring

/-- No count, eigenfunction assertion for a seed, or modular-form coefficient
is assumed. The only hypotheses beyond the cutoff and seed data are the two
numeric estimates on the fixed frame-row sums for this prime. -/
theorem large (p : Nat) (hp : 1022 ≤ p) (h4 : DegreeFourBound p) (h6 : DegreeSixBound p)
    (v : Triple) (hv : 0 < A395008HeckeBound.norm v) (hzy : v.2.2 ≤ v.2.1) (hyx : v.2.1 ≤ v.1) :
    Narrow (A395008HeckeBound.norm v*p^2) :=
  allSeeds hp (positive p) h4 h6 v hv hzy hyx

private theorem seeds {m : Nat} (hm : m ∈ [1, 5, 10, 13, 25, 37, 58, 85, 91, 130, 157, 235, 307, 357, 397, 445, 802, 1258]) :
    ∃ v : Triple, 0 < A395008HeckeBound.norm v ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1 ∧ A395008HeckeBound.norm v=m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1,0,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(2,1,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(3,1,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(3,2,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(4,3,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(6,1,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(7,3,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(7,6,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(9,3,1),by decide,by decide,by decide,by decide⟩
  · exact ⟨(9,7,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(11,6,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(15,3,1),by decide,by decide,by decide,by decide⟩
  · exact ⟨(15,9,1),by decide,by decide,by decide,by decide⟩
  · exact ⟨(16,10,1),by decide,by decide,by decide,by decide⟩
  · exact ⟨(18,8,3),by decide,by decide,by decide,by decide⟩
  · exact ⟨(18,11,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(21,19,0),by decide,by decide,by decide,by decide⟩
  · exact ⟨(27,23,0),by decide,by decide,by decide,by decide⟩

/-- The conclusion is the literal mathematical proposition of H2 in PR #128726. -/
theorem exceptionalH2
    (four : ∀ p : Nat, p.Prime → 1022 ≤ p → DegreeFourBound p)
    (six : ∀ p : Nat, p.Prime → 1022 ≤ p → DegreeSixBound p) :
    ∀ m ∈ ([1, 5, 10, 13, 25, 37, 58, 85, 91, 130, 157, 235, 307, 357, 397, 445, 802, 1258] : List Nat), ∀ p : Nat, p.Prime → p≠2 → 1258 < m*p^2 →
    ∃ x y z : Nat, z ≤ y ∧ y ≤ x ∧ m*p^2=x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*(m*p^2) := by
  intro m hm p pp p2 hmsize
  change Narrow (m*p^2)
  have odd := pp.eq_two_or_odd.resolve_left p2
  by_cases small : p ≤ 251
  · exact A395008OddThrough251.finiteRange hm odd small hmsize
  by_cases middle : p ≤ 1021
  · exact A395008LargeOddRange.largeRange hm odd (by omega) middle hmsize
  have hp : 1022 ≤ p := by omega
  obtain ⟨v,hv,hzy,hyx,eq⟩ := seeds hm
  have hh := large p hp (four p pp hp) (six p pp hp) v hv hzy hyx
  simpa only [eq] using hh

#print axioms positive
#print axioms exceptionalH2
end A395008HurwitzPrime
