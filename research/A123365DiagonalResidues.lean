import A123365BothTwo

namespace A123365BothTwo
open A123365TwoPrime OMA.S_oeis_a123365

private def countResidue (q a : ℕ) := ((q^2+q+1)*(q^2*q^a+q^2+1))%8

private theorem localResidue {q a : ℕ} (hq : q.Prime) (hm : q%3=2) (h : a=2 ∨ a=5) :
    cubes (q^a)%8=countResidue (q%8) a := by
  have ha : a%3=2 := by omega
  have f := congrArg (fun n : ℕ => n%8) (closed_count q a hq hm)
  have H : ∀ i c : Fin 8, ∀ e : Fin 6, (e.val=2 ∨ e.val=5) →
      ((i.val^2+i.val+1)*c.val)%8=(i.val^2*i.val^e.val+(i.val^2+1))%8 →
      c.val=countResidue i.val e.val := by decide +kernel
  apply H ⟨q%8,by omega⟩ ⟨cubes (q^a)%8,by omega⟩ ⟨a,by omega⟩ h
  simpa [correction,ha,Nat.pow_mod,Nat.add_mod,Nat.mul_mod] using f

/-- Both surviving diagonal equations force the two prime bases to agree
modulo 24. The bound on their separation is independent of their size. -/
theorem prime_residues {p q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq3 : q%3=2) (hr3 : r%3=2) (hlo : 11≤q) (hlt : q<r)
    (hpp : p.Prime) (hp : p%3=1) (hpc : p<2*q) (ha : a%3=2) (hb : b%3=2)
    (e : (p+2)*cubes (q^a*r^b)=p*(q^a*r^b)+2) : q%24=r%24 := by
  obtain ⟨hab,haa⟩ : a=b ∧ (a=2 ∨ a=5) := by
    have := exponent_pairs hq hr hq3 hr3 hlo hlt hp hpc ha hb e
    omega
  subst b
  have hq2 : q%2=1 := by have := hq.eq_two_or_odd; omega
  have hr2 : r%2=1 := by have := hr.eq_two_or_odd; omega
  have hp2 : p%2=1 := by have := hpp.eq_two_or_odd; omega
  have cop := (Nat.coprime_primes hq hr).2 hlt.ne
  rw [L3_cubes_mul _ _ ((cop.pow_left a).pow_right a)] at e
  have E := congrArg (fun n : ℕ => n%8) e
  have chk : ∀ i j t : Fin 8, ∀ s : Fin 6,
      (s.val=2 ∨ s.val=5) → i.val%2=1 → j.val%2=1 → t.val%2=1 →
      ((t.val+2)*(countResidue i.val s.val * countResidue j.val s.val))%8=
      (t.val*(i.val^s.val*j.val^s.val)+2)%8 → i.val=j.val := by decide +kernel
  have M : q%8=r%8 := by
    apply chk ⟨q%8,by omega⟩ ⟨r%8,by omega⟩ ⟨p%8,by omega⟩ ⟨a,by omega⟩ haa
    · simpa [Nat.mod_mod_of_dvd q (by decide : 2∣8)] using hq2
    · simpa [Nat.mod_mod_of_dvd r (by decide : 2∣8)] using hr2
    · simpa [Nat.mod_mod_of_dvd p (by decide : 2∣8)] using hp2
    · have L := localResidue hq hq3 haa
      have R := localResidue hr hr3 haa
      simpa [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,←L,←R] using E
  have mod24 : ∀ i j : Fin 24, i.val%3=j.val%3 → i.val%8=j.val%8 → i.val=j.val := by decide +kernel
  apply mod24 ⟨q%24,by omega⟩ ⟨r%24,by omega⟩
  · simpa only [Nat.mod_mod_of_dvd _ (by decide : 3∣24)] using hq3.trans hr3.symm
  · simpa only [Nat.mod_mod_of_dvd _ (by decide : 8∣24)] using M

end A123365BothTwo
