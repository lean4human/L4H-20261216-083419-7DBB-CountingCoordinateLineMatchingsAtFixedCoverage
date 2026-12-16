import Target
import LineLower

open Filter Topology
open scoped Classical

theorem wishpool_solution : wishpool_target_prop := by
  intro q hq θ hθ hθ1
  open CoordinatePacking in
  obtain ⟨t,ht,hc⟩ := coverage_fraction (q := q) (r := 1) hq hθ1
  open CoordinatePacking in
  let c : ℝ := 1-(1-((q:ℝ)^2)⁻¹)^t
  open CoordinatePacking in
  let R (d : ℕ) := Real.log (gkwLineMatchings q d θ)/(lineScale q d*Real.log d)
  have lim : Tendsto R atTop (𝓝 θ) := by
    open CoordinatePacking in
    have fl := line_fraction hq hθ
    have inv := tendsto_inv_atTop_zero.comp CoordinateCube.growing_log
    have top := Nat.tendsto_div_const_atTop (Nat.ne_of_gt ht)
    have logs := block_log_scale (q := q) (r := 1) ht
    simp only [Nat.choose_one_right, Nat.mul_one, Nat.cast_one] at logs
    have ll := (fl.add ((logs.sub (tendsto_const_nhds (x := (1:ℝ)))).const_mul c)).sub inv
    simp only [sub_self,mul_zero,add_zero,sub_zero] at ll
    have uu := fl.add inv
    simp only [add_zero] at uu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ll uu
    · filter_upwards [tendsto_atTop.mp top 3,eventually_ge_atTop (2:ℕ)] with d hk hd
      exact (lower_line_log hq ht hθ hd hk (by simpa using hc)).2
    · filter_upwards [tendsto_atTop.mp top 3,eventually_ge_atTop (2:ℕ)] with d hk hd
      have pos := (lower_line_log hq ht hθ hd hk (by simpa using hc)).1
      let n := lineScale q d
      let j := lineSize q d θ
      have np : 0 < n := by unfold n lineScale; positivity
      have dp : 0 < Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast (show 1<d by omega))
      have h := Real.log_le_log pos (CoordinateCube.line_family_upper hq (by omega) θ)
      change _ ≤ Real.log ((d:ℝ)^j*Real.exp n) at h
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at h
      apply (div_le_iff₀ (mul_pos np dp)).mpr
      refine h.trans_eq ?_
      change _ = ((j:ℝ)/n + (Real.log (d:ℝ))⁻¹)*(n*Real.log d)
      field_simp [np.ne',dp.ne']
  open CoordinatePacking in
  refine (lim.div_const (q:ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  rw [line_scale_power (q := q) hd]
  unfold R
  ring
