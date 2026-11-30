import SquarefreeZero

namespace A395008SquarefreeZero

private theorem cap_coordinate {a b c : ℤ} (hs : 0<a+b+c)
    (h : 9*(a^2+b^2+c^2)≤4*(a+b+c)^2) : 0≤a := by
  by_contra! hneg
  have hsum : 0 ≤ b+c+(a+b+c) := by omega
  nlinarith [mul_nonneg (show 0 ≤ -a by omega) hsum, sq_nonneg (b-c),sq_nonneg a,
    sq_nonneg b,sq_nonneg c]

private theorem cap_diff {a b c : ℤ} (h : 9*(a^2+b^2+c^2)≤4*(a+b+c)^2) :
    2*(a-b)^2≤a^2+b^2+c^2 := by
  nlinarith [sq_nonneg (a+b-2*c)]

/-- A lattice point in the 30-degree cap around the positive diagonal gives a
venue witness, regardless of the order or signs of its original coordinates. -/
theorem venue_of_diagonal_cap {n : ℕ} {a b c : ℤ} (hn : a^2+b^2+c^2=n) (hs : 0<a+b+c)
    (hc : 9*(n:ℤ)≤4*(a+b+c)^2) : VenueWidth n := by
  have h : 9*(a^2+b^2+c^2)≤4*(a+b+c)^2 := by simpa [hn] using hc
  have ha := cap_coordinate hs h
  have hb : 0≤b := cap_coordinate (a:=b) (b:=a) (c:=c) (by omega) (by nlinarith)
  have hcz : 0≤c := cap_coordinate (a:=c) (b:=a) (c:=b) (by omega) (by nlinarith)
  have hab := cap_diff h
  have hbc : 2*(b-c)^2≤n := by
    have := cap_diff (a:=b) (b:=c) (c:=a) (by nlinarith : 9*(b^2+c^2+a^2)≤4*(b+c+a)^2)
    nlinarith
  have hac : 2*(a-c)^2≤n := by
    have := cap_diff (a:=a) (b:=c) (c:=b) (by nlinarith : 9*(a^2+c^2+b^2)≤4*(a+c+b)^2)
    nlinarith
  have sorted (x y z : ℤ) (hz : 0≤z) (hzy : z≤y) (hyx : y≤x)
      (he : x^2+y^2+z^2=n) (hw : 2*(x-z)^2≤n) : VenueWidth n := by
    refine ⟨x.toNat,y.toNat,z.toNat,by omega,by omega,?_,?_⟩
    · have hx' : (x.toNat:ℤ)=x := by omega
      have hy' : (y.toNat:ℤ)=y := by omega
      have hz' : (z.toNat:ℤ)=z := by omega
      exact_mod_cast (show (n:ℤ)=(x.toNat:ℤ)^2+(y.toNat:ℤ)^2+(z.toNat:ℤ)^2 by rw [hx',hy',hz',he])
    · have hd : (↑(x.toNat-z.toNat):ℤ)=x-z := by omega
      exact_mod_cast (show 148*(↑(x.toNat-z.toNat):ℤ)^2≤81*(n:ℤ) by rw [hd]; nlinarith [sq_nonneg (x-z)])
  rcases le_total a b with h1|h1 <;> rcases le_total a c with h2|h2 <;> rcases le_total b c with h3|h3
  all_goals first
    | exact sorted a b c hcz (by omega) (by omega) (by nlinarith) (by nlinarith)
    | exact sorted a c b hb (by omega) (by omega) (by nlinarith) (by nlinarith)
    | exact sorted b a c hcz (by omega) (by omega) (by nlinarith) (by nlinarith)
    | exact sorted b c a ha (by omega) (by omega) (by nlinarith) (by nlinarith)
    | exact sorted c a b hb (by omega) (by omega) (by nlinarith) (by nlinarith)
    | exact sorted c b a ha (by omega) (by omega) (by nlinarith) (by nlinarith)

/-- On this entire ray the congruence permitting an integral reflection forces
all signs to agree. The triple is in arithmetic progression, so reflecting then
reordering returns it unchanged. It violates the requested width for k ≥ 2. -/
theorem arithmetic_progression_trap {k : ℤ} (hk : 2≤k) :
    (∀ e f : ℤ, (e=1 ∨ e= -1) → (f=1 ∨ f= -1) →
       (3 ∣ (6*k+1)+e*(3*k+1)+f ↔ e=1 ∧ f=1)) ∧
    (2*((6*k+1)+(3*k+1)+1)/3-(6*k+1)=1) ∧
    (2*((6*k+1)+(3*k+1)+1)/3-(3*k+1)=3*k+1) ∧
    (2*((6*k+1)+(3*k+1)+1)/3-1=6*k+1) ∧
    81*((6*k+1)^2+(3*k+1)^2+1)<148*((6*k+1)-1)^2 := by
  refine ⟨?_,by omega,by omega,by omega,?_⟩
  · intro e f he hf
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simp <;> omega
  · nlinarith [mul_nonneg (show 0≤k-2 by omega) (show 0≤k by omega)]

theorem trap_is_eligible :
    1258<3027 ∧ Squarefree (3027:ℕ) ∧ 3027%8≠7 ∧ 3027%3=0 ∧
    (49:ℕ)^2+25^2+1^2=3027 ∧ VenueWidth 3027 := by
  refine ⟨by decide,by decide +kernel,by decide,by decide,by decide,35,31,29,?_,?_,?_,?_⟩ <;> decide

/-- The cubic congruence is also necessary after removal of a square factor. -/
theorem norm_iff_cubic {d : ℕ} : BinaryNorm d ↔
    ∃ c m : ℕ, d=c^2*m ∧ Odd m ∧ ∃ r : ZMod m, r^2+r+1=0 := by
  constructor
  · rintro ⟨a,b,hd⟩
    obtain ⟨u,v,hcop,ha,hb⟩ := Nat.exists_coprime a b
    let m := u^2+u*v+v^2
    have ho : Odd m := by
      have hnot : ¬(2∣u ∧ 2∣v) := by
        rintro ⟨hu,hv⟩
        have hh := Nat.dvd_gcd hu hv
        rw [hcop.gcd_eq_one] at hh
        omega
      have hpar : m%2=1 := by
        dsimp [m]
        have hu : u%2=0 ∨ u%2=1 := by omega
        have hv : v%2=0 ∨ v%2=1 := by omega
        rcases hu with hu|hu <;> rcases hv with hv|hv <;> first
          | omega
          | simp [sq,Nat.add_mod,Nat.mul_mod,hu,hv]
      exact Nat.odd_iff.mpr hpar
    have hc : v.Coprime m := by
      have eq : m=u^2+(u+v)*v := by dsimp [m]; ring
      rw [eq,Nat.coprime_add_mul_right_right]
      exact hcop.symm.pow_right _
    let e := ZMod.unitOfCoprime v hc
    let vi : ZMod m := ↑e⁻¹
    have hi : (v:ZMod m)*vi=1 := by
      change (v:ZMod m)*(↑e⁻¹:ZMod m)=1
      rw [← ZMod.coe_unitOfCoprime v hc]
      exact e.mul_inv
    have hz : (u:ZMod m)^2+u*v+v^2=0 := by
      have hcast := ZMod.natCast_self m
      change ((u^2+u*v+v^2:ℕ):ZMod m)=0 at hcast
      push_cast at hcast
      exact hcast
    refine ⟨a.gcd b,m,?_,ho,(u:ZMod m)*vi,?_⟩
    · calc
        d = (u*(a.gcd b))^2+(u*(a.gcd b))*(v*(a.gcd b))+(v*(a.gcd b))^2 := by
          simpa only [← ha,← hb] using hd
        _ = (a.gcd b)^2*m := by dsimp [m];ring
    · calc
        ((u:ZMod m)*vi)^2+(u:ZMod m)*vi+1 =
            ((u:ZMod m)*vi)^2+(u:ZMod m)*vi*((v:ZMod m)*vi)+((v:ZMod m)*vi)^2 := by rw [hi];ring
        _ = ((u:ZMod m)^2+u*v+v^2)*vi^2 := by ring
        _ = 0 := by rw [hz,zero_mul]
  · rintro ⟨c,m,hd,ho,r,hr⟩
    obtain ⟨a,b,he⟩ := norm_of_cubic_root ho r hr
    exact ⟨c*a,c*b,by rw [hd,he];ring⟩

/-- A sorted lattice point in the fixed cap also supplies all four inputs of
the earlier arithmetic window, via the converse to the norm criterion. -/
theorem window_of_diagonal_cap {n x y z : ℕ} (hzy : z≤y) (hyx : y≤x)
    (hn : n=x^2+y^2+z^2) (hc : 9*n≤4*(x+y+z)^2) :
    ∃ s c m : ℕ, s^2+2*(c^2*m)=3*n ∧ 645*n≤296*s^2 ∧ Odd m ∧
      ∃ r : ZMod m, r^2+r+1=0 := by
  let d := (x-y)^2+(x-y)*(y-z)+(y-z)^2
  have hd : BinaryNorm d := ⟨x-y,y-z,rfl⟩
  obtain ⟨c,m,he,ho,r,hr⟩ := norm_iff_cubic.mp hd
  exact ⟨x+y+z,c,m,by rw [← he]; exact norm_of_triple hzy hyx hn,by omega,ho,r,hr⟩

end A395008SquarefreeZero
