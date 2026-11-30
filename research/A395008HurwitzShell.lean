import Lean
import A395008HeckeBound
import A395008CubicProjection

namespace A395008HurwitzShell
open A395008Moment A395008TwentyFive A395008HeckeBound

structure Q where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
deriving DecidableEq

-- The four coordinates are a+e/2, b+e/2, c+e/2, d+e/2 with e=0 or 1.
def qnorm (q : Q) : Int :=
  q.a^2+q.b^2+q.c^2+q.d^2+q.e*(q.a+q.b+q.c+q.d)+q.e^2

def coefficients (p : Nat) : List Int :=
  (List.range (2*p+1)).map (fun (i : Nat) => (i : Int)-(p : Int))

def quaternions (p : Nat) : List Q :=
  ([0,1] : List Int).flatMap fun e =>
    (coefficients p).flatMap fun a =>
      (coefficients p).flatMap fun b =>
        (coefficients p).flatMap fun c =>
          (coefficients p).flatMap fun d =>
            let q := Q.mk a b c d e
            if qnorm q = (p : Int) then [q] else []

private theorem shell_norm {p : Nat} {q : Q} (h : q ∈ quaternions p) : qnorm q = (p : Int) := by
  simp only [quaternions,List.mem_flatMap] at h
  obtain ⟨e,_,a,_,b,_,c,_,d,_,hq⟩ := h
  split at hq <;> simp_all

private def diag (a b c d e : Int) := a^2+b^2-c^2-d^2+e*(a+b-c-d)
private def minus (a b c d e : Int) := 2*(b*c-a*d)+e*(b+c-a-d)
private def plus (a b c d e : Int) := 2*(b*c+a*d)+e*(a+b+c+d)+e^2
abbrev IPoint := Int × Int × Int

/-- Imaginary coordinates of q v q-bar, evaluated with integer coefficients. -/
def rotate (q : Q) (v : Triple) : IPoint :=
  let ⟨a,b,c,d,e⟩ := q
  let x : Int := v.1
  let y : Int := v.2.1
  let z : Int := v.2.2
  (diag a b c d e*x + minus a b c d e*y + plus a b d c e*z,
   plus a b c d e*x + diag a c b d e*y + minus a c d b e*z,
   minus a b d c e*x + plus a c d b e*y + diag a d b c e*z)

private theorem columnNorm (a b c d e : Int) :
    (diag a b c d e)^2+(plus a b c d e)^2+(minus a b d c e)^2 =
    (qnorm ⟨a,b,c,d,e⟩)^2 := by unfold diag plus minus qnorm; grind

private theorem columnDot (a b c d e : Int) :
    diag a b c d e*minus a b c d e + plus a b c d e*diag a c b d e +
    minus a b d c e*plus a c d b e = 0 := by unfold diag plus minus; grind

private theorem norm_rotate (q : Q) (v : Triple) :
    (rotate q v).1^2+(rotate q v).2.1^2+(rotate q v).2.2^2 =
    (norm v : Int)*(qnorm q)^2 := by
  rcases q with ⟨a,b,c,d,e⟩
  simp only [rotate,norm,Int.natCast_add,Int.natCast_pow]
  unfold diag plus minus qnorm
  grind

private def sort (a b c : Nat) : Triple :=
  if a ≤ b then
    if b ≤ c then (c,b,a) else if a ≤ c then (b,c,a) else (b,a,c)
  else
    if a ≤ c then (c,a,b) else if b ≤ c then (a,c,b) else (a,b,c)

private theorem sorted (a b c : Nat) :
    (sort a b c).2.2 ≤ (sort a b c).2.1 ∧ (sort a b c).2.1 ≤ (sort a b c).1 ∧
    norm (sort a b c) = a^2+b^2+c^2 := by
  unfold sort; split <;> split <;> first | (split <;> simp [norm] <;> omega) | (simp [norm] <;> omega)

def image (q : Q) (v : Triple) : Triple :=
  let w := rotate q v
  sort w.1.natAbs w.2.1.natAbs w.2.2.natAbs

def shell (p : Nat) (v : Triple) := (quaternions p).map (fun q => image q v)

theorem geometry {p : Nat} {v w : Triple} (h : w ∈ shell p v) :
    w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1 ∧ norm w = norm v*p^2 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have hn := norm_rotate q v
  rw [shell_norm hq] at hn
  have ss := sorted (rotate q v).1.natAbs (rotate q v).2.1.natAbs (rotate q v).2.2.natAbs
  refine ⟨ss.1,ss.2.1,ss.2.2.trans ?_⟩
  have hab (x : Int) : ((x.natAbs^2 : Nat) : Int) = x^2 := by
    have h := @Int.natAbs_mul_self x
    rw [Nat.pow_two]; grind
  have ce : (((rotate q v).1.natAbs^2+(rotate q v).2.1.natAbs^2+(rotate q v).2.2.natAbs^2 : Nat) : Int) =
      (norm v : Int)*(p : Int)^2 := by simpa only [Int.natCast_add,hab] using hn
  rw [← Int.natCast_pow, ← Int.natCast_mul] at ce
  exact Int.ofNat_inj.mp ce

private theorem box (p : Nat) (z e : Int) (he : 0 ≤ e ∧ e ≤ 1)
    (hs : (2*z+e)^2 ≤ 4*(p : Int)) : z ∈ coefficients p := by
  have impossible (t : Int) (ht : 2*(p : Int)+1 ≤ t) (h₂ : t^2 ≤ 4*(p : Int)) : False := by
    have hn := Int.mul_nonneg (show 0 ≤ t-(2*(p : Int)+1) by omega)
      (show 0 ≤ t+(2*(p : Int)+1) by omega)
    have sq := Int.sq_nonneg (p : Int)
    grind
  have upper : z ≤ (p : Int) := by
    apply Classical.byContradiction; intro h
    exact impossible (2*z+e) (by omega) hs
  have lower : -(p : Int) ≤ z := by
    apply Classical.byContradiction; intro h
    exact impossible (-(2*z+e)) (by omega) (by grind)
  apply List.mem_map.mpr
  refine ⟨(z+p).toNat,List.mem_range.mpr (by omega),?_⟩
  omega

/-- The finite enumeration includes every integral or half-integral tuple
of the indicated norm, including tuples with negative half-coordinates. -/
theorem membership {p : Nat} {q : Q} :
    q ∈ quaternions p ↔ (q.e=0 ∨ q.e=1) ∧ qnorm q=(p : Int) := by
  constructor
  · intro h
    have n := shell_norm h
    simp only [quaternions,List.mem_flatMap] at h
    obtain ⟨e,he,a,_,b,_,c,_,d,_,h⟩ := h
    split at h <;> simp_all
  · rintro ⟨he,hn⟩
    rcases q with ⟨a,b,c,d,e⟩
    change e=0 ∨ e=1 at he
    have lim : 0 ≤ e ∧ e ≤ 1 := by omega
    have hsum : (2*a+e)^2+(2*b+e)^2+(2*c+e)^2+(2*d+e)^2=4*(p : Int) := by
      unfold qnorm at hn; grind
    have A := Int.sq_nonneg (2*a+e); have B := Int.sq_nonneg (2*b+e)
    have C := Int.sq_nonneg (2*c+e); have D := Int.sq_nonneg (2*d+e)
    simp only [quaternions,List.mem_flatMap]
    refine ⟨e,by simp; omega,a,box p a e lim (by omega),b,box p b e lim (by omega),
      c,box p c e lim (by omega),d,box p d e lim (by omega),?_⟩
    simp [hn]

/-- Squared form of the sharp normalized multiplier 2 sqrt(p)/(p+1).
No rounding by the eventual cutoff is involved. -/
theorem spectralBound {p l : Nat} {raw value coefficient : Int}
    (trace : raw=24*coefficient*value)
    (deligne : coefficient.natAbs^2 ≤ 4*p^(2*l+1)) :
    (p+1)^2*raw.natAbs^2 ≤ 4*p*((24*(p+1))*p^l*value.natAbs)^2 := by
  have hpow : p^(2*l+1)=p*(p^l)^2 := by
    rw [Nat.pow_succ,Nat.mul_comm 2 l,Nat.pow_mul]; grind
  rw [hpow] at deligne
  have hh := Nat.mul_le_mul_right ((p+1)^2*24^2*value.natAbs^2) deligne
  rw [trace]; simp only [Int.natAbs_mul]; change (p+1)^2*(24*coefficient.natAbs*value.natAbs)^2 ≤ _
  grind

/-- Actual shell and actual harmonic evaluations. The three unresolved
inputs are the shell count, and the two Jacquet--Langlands/Deligne packages. -/
theorem narrow_of_hurwitz_inputs {p : Nat} (hp : 1022 ≤ p) (v : Triple)
    (hm : 0 < norm v) (hzy : v.2.2 ≤ v.2.1) (hyx : v.2.1 ≤ v.1)
    (count : (quaternions p).length=24*(p+1))
    (weight10 : ∃ a : Int, ((shell p v).map h4).sum=24*a*h4 v ∧ a.natAbs^2 ≤ 4*p^9)
    (weight14 : ∃ a : Int, ((shell p v).map h6).sum=24*a*h6 v ∧ a.natAbs^2 ≤ 4*p^13) :
    Narrow (norm v*p^2) := by
  obtain ⟨a4,t4,d4⟩ := weight10; obtain ⟨a6,t6,d6⟩ := weight14
  exact narrow_of_coefficients hp v hm hzy hyx (shell p v) (by simpa [shell] using count)
    (fun _ h => geometry h) a4 a6 t4 t6 d4 d6

def frame (q : Q) : A395008CubicProjection.Frame :=
  let ⟨a,b,c,d,e⟩ := q
  ((diag a b c d e, minus a b c d e, plus a b d c e),
   (plus a b c d e, diag a c b d e, minus a c d b e),
   (minus a b d c e,plus a c d b e,diag a d b c e))

open A395008CubicProjection in
theorem frameGeometry (q : Q) :
    sq (frame q).1=(qnorm q)^2 ∧ sq (frame q).2.1=(qnorm q)^2 ∧
    sq (frame q).2.2=(qnorm q)^2 ∧ ∀ w, sq (applyFrame (frame q) w)=(qnorm q)^2*sq w := by
  rcases q with ⟨a,b,c,d,e⟩; refine ⟨?_,?_,?_,?_⟩
  · simp [frame,sq,diag,plus,minus,qnorm]; grind
  · simp [frame,sq,diag,plus,minus,qnorm]; grind
  · simp [frame,sq,diag,plus,minus,qnorm]; grind
  · rintro ⟨x,y,z⟩; simp [frame,sq,dot,applyFrame,diag,plus,minus,qnorm]; grind

def canonical (w : IPoint) := sort w.1.natAbs w.2.1.natAbs w.2.2.natAbs

private theorem unsorted_casts (x y z : Int) :
    ((norm (x.natAbs,y.natAbs,z.natAbs) : Nat) : Int) = A395008CubicProjection.sq (x,y,z) ∧
    h4 (x.natAbs,y.natAbs,z.natAbs)=A395008CubicProjection.fourth (x,y,z) ∧
    h6 (x.natAbs,y.natAbs,z.natAbs)=A395008CubicProjection.sixth (x,y,z) := by
  have absSq (i : Int) : (i.natAbs : Int)^2=i^2 := by
    have h := @Int.natAbs_mul_self i; rw [Int.natCast_mul] at h; grind
  have hx := absSq x; have hy := absSq y; have hz := absSq z
  simp [norm,h4,h6,sym2,moment,A395008CubicProjection.sq,A395008CubicProjection.fourth,
    A395008CubicProjection.sixth,Int.natCast_add,Int.natCast_pow,Int.natCast_mul]
  grind

open A395008CubicProjection in
theorem canonical_spec (w : IPoint) :
    (canonical w).2.2 ≤ (canonical w).2.1 ∧ (canonical w).2.1 ≤ (canonical w).1 ∧
    ((norm (canonical w) : Nat) : Int)=sq w ∧ h4 (canonical w)=fourth w ∧ h6 (canonical w)=sixth w := by
  rcases w with ⟨x,y,z⟩
  have ss := sorted x.natAbs y.natAbs z.natAbs
  refine ⟨ss.1,ss.2.1,?_⟩
  simp only [canonical]
  unfold sort
  split <;> split <;> first | split | skip
  all_goals first
    | exact unsorted_casts x y z
    | (have t := unsorted_casts x y z
       simp only [norm,h4,h6,sym2,moment,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at t ⊢
       grind)

#print axioms membership
#print axioms spectralBound
#print axioms narrow_of_hurwitz_inputs
end A395008HurwitzShell
