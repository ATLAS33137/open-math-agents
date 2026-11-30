import A395008HurwitzShell

namespace A395008UniformTraces
open A395008CubicProjection A395008HeckeBound A395008Moment A395008TwentyFive A395008HurwitzShell

def seed (v : Triple) : V := ((v.1 : Int),(v.2.1 : Int),(v.2.2 : Int))
private theorem seed_eval (v : Triple) :
    sq (seed v)=(norm v : Int) ∧ fourth (seed v)=h4 v ∧ sixth (seed v)=h6 v := by
  simp [seed,sq,fourth,sixth,h4,h6,norm,sym2,moment,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]

def fiber (q : Q) (v : Triple) :=
  (orbit (seed v)).map (fun w => canonical (applyFrame (frame q) w))
def images (L : List Q) (v : Triple) := L.flatMap (fun q => fiber q v)
def rowTrace (H : V → Int) (q : Q) :=
  H (frame q).1 + H (frame q).2.1 + H (frame q).2.2
def trace (H : V → Int) (p : Nat) : Int := ((quaternions p).map (rowTrace H)).sum

private theorem fiber_four (q : Q) (v : Triple) :
    ((fiber q v).map h4).sum = -8*h4 v*rowTrace fourth q := by
  obtain ⟨a,b,c,h⟩ := frameGeometry q
  have t := frameFour (frame q) (seed v) (qnorm q^2) a b c h
  have he : (fiber q v).map h4 = (orbit (seed v)).map (fun w => fourth (applyFrame (frame q) w)) := by
    unfold fiber; rw [List.map_map]
    exact List.map_congr_left (fun w _ => (canonical_spec _).2.2.2.1)
  rw [he,t,(seed_eval v).2.1]; rfl

private theorem fiber_six (q : Q) (v : Triple) :
    5*((fiber q v).map h6).sum = 4*h6 v*rowTrace sixth q := by
  obtain ⟨a,b,c,h⟩ := frameGeometry q
  have t := frameSix (frame q) (seed v) (qnorm q^2) a b c h
  have he : (fiber q v).map h6 = (orbit (seed v)).map (fun w => sixth (applyFrame (frame q) w)) := by
    unfold fiber; rw [List.map_map]
    exact List.map_congr_left (fun w _ => (canonical_spec _).2.2.2.2)
  rw [he,t,(seed_eval v).2.2]; rfl

/-- The exact evaluation on every seed factors through two fixed integer traces
of the quaternion frames. The identities do not use cusp forms. -/
theorem exactTraces (L : List Q) (v : Triple) :
    ((images L v).map h4).sum = -8*h4 v*(L.map (rowTrace fourth)).sum ∧
    5*((images L v).map h6).sum = 4*h6 v*(L.map (rowTrace sixth)).sum := by
  induction L with
  | nil => simp [images]
  | cons q qs ih =>
    have a := fiber_four q v
    have b := fiber_six q v
    change (((fiber q v ++ images qs v).map h4).sum = _ ∧
      5*((fiber q v ++ images qs v).map h6).sum = _)
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    grind

private theorem image_length (L : List Q) (v : Triple) : (images L v).length=24*L.length := by
  induction L with
  | nil => simp [images]
  | cons q qs ih =>
    change (fiber q v ++ images qs v).length=_
    rw [List.length_append,ih]
    have h : (fiber q v).length=24 := by simp [fiber,orbit]
    rw [h,List.length_cons]; omega

private theorem image_geometry {w v : Triple} {p : Nat} (hw : w ∈ images (quaternions p) v) :
    w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1 ∧ norm w=norm v*p^2 := by
  obtain ⟨q,hq,hf⟩ := List.mem_flatMap.mp hw
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
  have a := canonical_spec (applyFrame (frame q) s)
  refine ⟨a.1,a.2.1,Int.ofNat_inj.mp ?_⟩
  have g := (frameGeometry q).2.2.2 s
  rw [(membership.mp hq).2,orbitSq hs,(seed_eval v).1] at g
  rw [a.2.2.1,g,Int.natCast_mul,Int.natCast_pow]; grind

private theorem attenuate {p B u : Nat} (hp : 1022 ≤ p)
    (d : (p+1)^2*u^2 ≤ 4*p*B^2) : 16*u ≤ B := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have base : 1024*p ≤ (p+1)^2 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hp; grind
  have hb := Nat.mul_le_mul_right (u^2) base
  have mixed : (4*p)*(16*u)^2 ≤ (4*p)*B^2 := by grind
  exact Nat.le_of_mul_le_mul_left mixed (by omega)

/-- Two explicit inequalities for integer frame-row sums at p replace the
generic modular-coefficient and per-seed assumptions. The Hurwitz count
need not be evaluated, only its positivity is used. -/
theorem allSeeds {p : Nat} (hp : 1022 ≤ p) (positive : 0 < (quaternions p).length)
    (d4 : (p+1)^2*(trace fourth p).natAbs^2 ≤
      4*p*(3*(quaternions p).length*p^4)^2)
    (d6 : (p+1)^2*(trace sixth p).natAbs^2 ≤
      4*p*(30*(quaternions p).length*p^6)^2)
    (v : Triple) (hv : 0 < norm v) (hzy : v.2.2 ≤ v.2.1) (hyx : v.2.1 ≤ v.1) :
    Narrow (norm v*p^2) := by
  let L := quaternions p
  have s4 := attenuate hp d4
  have s6 := attenuate hp d6
  have ht := exactTraces L v
  change ((images L v).map h4).sum = -8*h4 v*trace fourth p ∧
      5*((images L v).map h6).sum = 4*h6 v*trace sixth p at ht
  apply narrow_of_attenuation (by omega) v hv hzy hyx (images L v)
    (by rw [image_length]; change 0 < 24*(quaternions p).length; omega)
    (fun _ h => image_geometry h)
  · rw [ht.1,image_length]
    simp only [Int.natAbs_mul]
    change 16*(8*(h4 v).natAbs*(trace fourth p).natAbs) ≤ _
    have a := Nat.mul_le_mul_right (8*(h4 v).natAbs) s4
    dsimp [L]; grind
  · rw [image_length]
    have a := congrArg Int.natAbs ht.2
    simp only [Int.natAbs_mul] at a
    change 5*((images L v).map h6).sum.natAbs = 4*(h6 v).natAbs*(trace sixth p).natAbs at a
    have b := Nat.mul_le_mul_right (4*(h6 v).natAbs) s6
    change 16*((images L v).map h6).sum.natAbs ≤ 24*(quaternions p).length*p^6*(h6 v).natAbs
    grind

#print axioms exactTraces
#print axioms allSeeds
end A395008UniformTraces
