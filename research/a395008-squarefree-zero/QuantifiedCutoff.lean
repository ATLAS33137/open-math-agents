import A395008Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace A395008Cutoff

/-- Absolute fundamental discriminant of Q(sqrt(-n)) for the squarefree
inputs here. The map is injective even on the larger domain of all naturals. -/
def discriminantMagnitude (n : ℕ) : ℕ := if n%4=3 then n else 4*n

theorem discriminant_injective : Function.Injective discriminantMagnitude := by
  intro a b h
  unfold discriminantMagnitude at h
  split at h <;> split at h <;> omega

/-- Eliminating the common scale n^(1/112), with normalized Weyl sum bound
C*n^(53/112) and representation-count lower bound n^(55/112)/64. -/
theorem margin {t R F C : ℝ} (ht : 0<t) (hcount : t^55 ≤ 64*R)
    (herror : R/105 - C*t^53 ≤ F) (hcut : 11400*C ≤ t^2) :
    R < 256*F := by
  have ht53 : 0<t^53 := by positivity
  have he := mul_le_mul_of_nonneg_right hcut ht53.le
  have hp : t^2*t^53=t^55 := by ring
  rw [hp] at he
  have hR : 0<R := by
    have hpos : 0<t^55 := by positivity
    linarith
  linarith

/-- Applying the margin to the sum of the normalized moments over the
signed lattice sphere after taking absolute values and ordering each triple
with multiplicities preserved. -/
theorem narrow_of_quantified_bounds {n : ℕ} (hn : 0<n) {C : ℝ} (hC : 0≤C)
    (hcut : (11400*C)^56 ≤ (n:ℝ)) {shell : List A395008Moment.Triple}
    (geometry : ∀ v ∈ shell, v.2.2≤v.2.1 ∧ v.2.1≤v.1 ∧ n=v.1^2+v.2.1^2+v.2.2^2)
    (hcount : ((n:ℝ)^(1/112:ℝ))^55≤64*(shell.length:ℝ))
    (herror : (shell.length:ℝ)/105 - C*((n:ℝ)^(1/112:ℝ))^53 ≤
      ((shell.map A395008Moment.moment).sum:ℝ)/(n:ℝ)^3) :
    A395008TwentyFive.Narrow n := by
  let t : ℝ := (n:ℝ)^(1/112:ℝ)
  have ht : 0<t := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have ht112 : t^112=(n:ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hcut' : 11400*C ≤ t^2 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity : 0 ≤ t^2) (by decide : (56:ℕ)≠0)
    rw [← pow_mul] at hh
    norm_num [ht112] at hh
    linarith
  have hh := margin ht hcount herror hcut'
  have hpos : (0:ℝ)<(n:ℝ)^3 := by positivity
  rw [← mul_div_assoc, lt_div_iff₀ hpos] at hh
  apply A395008Moment.narrow_of_shell geometry
  exact_mod_cast hh

end A395008Cutoff
