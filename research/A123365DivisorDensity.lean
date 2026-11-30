import A123365TwoPrime

namespace A123365DivisorDensity
open OMA.S_oeis_a123365 A123365TwoPrime

/-- Any divisor gives a density bound even when it shares primes with its cofactor. -/
theorem density (D k : ℕ) (hd : 0 < D) (hk : 0 < k) :
    cubes (D*k) ≤ cubes D * k := by
  let : NeZero D := ⟨by omega⟩
  let : NeZero (D*k) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let f (y : Set.range (fun x : ZMod (D*k) => x^3)) :
      Set.range (fun x : ZMod D => x^3) × Fin k :=
    (⟨(y.val.val : ZMod D), by
       obtain ⟨a,ha⟩ := y.property
       refine ⟨(a.val : ZMod D), ?_⟩
       rw [← ha]
       change (a.val : ZMod D)^3 = ((a^3).val : ZMod D)
       rw [← Nat.cast_pow]
       have H : (a^3).val = a.val^3 % (D*k) := by
         conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_pow, ZMod.val_natCast]
       apply ZMod.val_injective D
       rw [H, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right D k)]⟩,
     ⟨y.val.val/D, (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.mul_comm] using ZMod.val_lt y.val)⟩)
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply ZMod.val_injective (D*k)
    have h₁ := congrArg (fun z => ZMod.val (Prod.fst z).val) h
    have h₂ := congrArg (fun z => Fin.val (Prod.snd z)) h
    change ((a.val.val : ZMod D)).val = ((b.val.val : ZMod D)).val at h₁
    change a.val.val / D = b.val.val / D at h₂
    simp only [ZMod.val_natCast] at h₁
    rw [← Nat.mod_add_div a.val.val D, h₁, h₂, Nat.mod_add_div]
  have H := Nat.card_le_card_of_injective f inj
  simpa [cubes, Nat.card_prod] using H

theorem divisible_by_3025 {B p : ℕ} (hB : 0<B) (hp : 7≤p) (h : 3025 ∣ B) :
    (p+2)*cubes B ≠ p*B+2 := by
  obtain ⟨k,rfl⟩ := h
  have u := density 3025 k (by decide) (by omega)
  have f := closed_count 5 2 (by decide) (by decide)
  have g := closed_count 11 2 (by decide) (by decide)
  norm_num [correction] at f g
  have eq := L3_cubes_mul 25 121 (by decide)
  norm_num at eq
  rw [eq] at u
  have a : cubes 25 = 21 := by omega
  have b : cubes 121 = 111 := by omega
  rw [a,b] at u
  intro he
  have w := Nat.mul_le_mul_left (p+2) u
  nlinarith only [he,w,Nat.mul_le_mul_right k hp]

/-- A 5-adic valuation of 2 modulo 6 rules out every coprime cofactor. -/
theorem five_exponent {a M p : ℕ} (hM : 0<M) (hc : (5^a).Coprime M)
    (ha : a%6=2) (hp : p.Prime) (hr : p%3=1) :
    (p+2)*cubes (5^a*M) ≠ p*(5^a*M)+2 := by
  intro he
  have ha' : a=6*(a/6)+2 := by omega
  let k := 5^(a-2)*M
  have hk : 0<k := Nat.mul_pos (by positivity) hM
  have hb : 5^a*M=25*k := by
    unfold k
    conv_lhs => rw [show a=(a-2)+2 by omega, pow_add]
    ring
  have u := density 25 k (by decide) hk
  have f := closed_count 5 2 (by decide) (by decide)
  norm_num [correction] at f
  have c25 : cubes 25=21 := by omega
  rw [c25, ← hb] at u
  have w := Nat.mul_le_mul_left (p+2) u
  have small : p<11 := by
    by_contra! large
    rw [hb] at he
    rw [hb] at w
    nlinarith only [he,w,Nat.mul_le_mul_right k large]
  have pp : p=7 := by
    have := hp.two_le
    interval_cases p <;> norm_num at *
    all_goals revert hp <;> decide
  subst p
  have cg := closed_count 5 a (by decide) (by decide)
  have r3 : a%3=2 := by omega
  have pw : 5^a%7=4 := by
    rw [ha', pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have v := congrArg (fun n : ℕ => n%7) cg
  simp only [correction, r3] at v
  norm_num [Nat.add_mod, Nat.mul_mod, pw] at v
  rw [L3_cubes_mul _ _ hc] at he
  have H := congrArg (fun n : ℕ => n%7) he
  have z : cubes (5^a)%7=0 := by omega
  norm_num [Nat.add_mod,Nat.mul_mod,z] at H

#print axioms five_exponent
#print axioms density
#print axioms divisible_by_3025
end A123365DivisorDensity
