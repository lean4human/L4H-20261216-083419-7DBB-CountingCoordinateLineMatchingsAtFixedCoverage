import Mathlib

namespace CoordinateCube

open Set Finset Filter Topology
open scoped Classical BigOperators

theorem growing_log : Tendsto (fun d : ℕ => Real.log (d:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem shifted_log_ratio (r : ℕ) :
    Tendsto (fun k : ℕ => Real.log (k:ℝ) / Real.log ((k+r:ℕ):ℝ)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    let K : ℝ := Real.log ((r:ℝ)+1)
    have g := (tendsto_atTop.mp growing_log) ((|t| * K+1)/(1-t))
    filter_upwards [g,Filter.eventually_ge_atTop (2:ℕ)] with k hlarge hk
    have k1 : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have lp : 0 < Real.log (k:ℝ) := Real.log_pos k1
    have k1' : (1:ℝ) < ((k+r:ℕ):ℝ) := by exact_mod_cast (show 1<k+r by omega)
    have lp' := Real.log_pos k1'
    have le₁ : Real.log (k:ℝ) ≤ Real.log ((k+r:ℕ):ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) r])
    have le₂ : Real.log ((k+r:ℕ):ℝ) ≤ Real.log (k:ℝ)+K := by
      have h := Real.log_le_log (x := ((k+r:ℕ):ℝ)) (y := (k:ℝ)*((r:ℝ)+1))
        (by positivity) (by
          push_cast
          have nn := mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith) (Nat.cast_nonneg (α := ℝ) r)
          linarith only [nn])
      rwa [Real.log_mul (by positivity) (by positivity)] at h
    have hl := (div_le_iff₀ (sub_pos.mpr ht)).mp hlarge
    apply (lt_div_iff₀ lp').mpr
    by_cases ht0 : 0 ≤ t
    · have h := mul_le_mul_of_nonneg_left le₂ ht0
      rw [abs_of_nonneg ht0] at hl
      linarith only [h,hl]
    · exact (mul_neg_of_neg_of_pos (lt_of_not_ge ht0) lp').trans lp
  · intro t ht
    filter_upwards [Filter.eventually_ge_atTop (2:ℕ)] with k hk
    have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have logp : 0 < Real.log ((k+r:ℕ):ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < k+r by omega))
    have mono := Real.log_le_log kp (show (k:ℝ) ≤ ((k+r:ℕ):ℝ) by exact_mod_cast Nat.le_add_right k r)
    exact ((div_le_iff₀ logp).mpr (by simpa only [one_mul] using mono)).trans_lt ht


end CoordinateCube
