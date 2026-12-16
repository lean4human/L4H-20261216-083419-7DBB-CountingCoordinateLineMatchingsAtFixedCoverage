import LineUpper
import PackingTruncate
import PackingAsymptotic

namespace CoordinatePacking

open Filter Topology Set
open scoped Classical

noncomputable def lineScale (q d : ℕ) : ℝ := (q:ℝ)^(d-1)
noncomputable def lineSize (q d : ℕ) (θ : ℝ) : ℕ := ⌊θ*lineScale q d⌋₊

theorem line_scale_power {q d : ℕ} (hd : 1 ≤ d) :
    (q:ℝ)^d = lineScale q d * q := by
  unfold lineScale
  nth_rw 1 [show d = d-1+1 by omega]
  exact pow_succ _ _

theorem line_scale_atTop {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (lineScale q) atTop atTop := by
  have q1 : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa [lineScale] using (tendsto_pow_atTop_atTop_of_one_lt q1)

theorem line_fraction {q : ℕ} (hq : 2 ≤ q) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun d => (lineSize q d θ:ℝ)/lineScale q d) atTop (𝓝 θ) :=
  (tendsto_nat_floor_mul_div_atTop hθ.le).comp (line_scale_atTop hq)

theorem exact_line_count {q d : ℕ} (θ : ℝ) :
    gkwLineMatchings q d θ = (exactMatch q d 1 (lineSize q d θ)).ncard := rfl

theorem choose_faces_upper {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (j : ℕ) :
    ((allFaces q d 1).card.choose j:ℝ) ≤ (d:ℝ)^j*Real.exp (lineScale q d) := by
  have count : (allFaces q d 1).card = q^(d-1)*d := by
    unfold allFaces
    rw [← Set.ncard_eq_toFinset_card (s := {B : Set (Point q d) | gkwCube B 1}),
      ← Set.fintypeCard_eq_ncard]
    exact CoordinateCube.line_count_pos_dim hq hd
  let w := (allFaces q d 1).card
  have cm : (w.choose j:ℝ) ≤ (w:ℝ)^j/(j.factorial:ℝ) := by
    have h := Nat.descFactorial_le_pow w j
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos j : (0:ℝ) < j.factorial)).mpr
    exact_mod_cast (mul_comm (w.choose j) j.factorial).trans_le h
  refine cm.trans ?_
  have cast : (w:ℝ) = lineScale q d*(d:ℝ) := by unfold w lineScale; rw [count]; push_cast; rfl
  rw [cast,mul_pow,mul_comm _ ((d:ℝ)^j),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by unfold lineScale; positivity) j)
    (by positivity)

theorem lower_line_log {q d t : ℕ} {θ : ℝ} (hq : 2 ≤ q) (ht : 0 < t)
    (hθ : 0 < θ) (hd : 2 ≤ d) (hk : 3 ≤ d/t)
    (hc : θ < 1-(1-((q:ℝ)^2)⁻¹)^t) :
    let c : ℝ := 1-(1-((q:ℝ)^2)⁻¹)^t
    let L : ℝ := ((d/t:ℕ):ℝ)/(2:ℝ)^(q^3:ℕ)
    0 < gkwLineMatchings q d θ ∧
      ((lineSize q d θ:ℝ)/lineScale q d)+c*(Real.log L/Real.log d-1)-(Real.log (d:ℝ))⁻¹ ≤
        Real.log (gkwLineMatchings q d θ)/(lineScale q d*Real.log d) := by
  let c : ℝ := 1-(1-((q:ℝ)^2)⁻¹)^t
  let L : ℝ := ((d/t:ℕ):ℝ)/(2:ℝ)^(q^3:ℕ)
  let n : ℝ := lineScale q d
  let j := lineSize q d θ
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have np : 0 < n := by unfold n lineScale; positivity
  have dp : 0 < Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have Lp : 0 < L := by
    have kp : (0:ℝ) < (d/t:ℕ) := by exact_mod_cast (show 0 < d/t by omega)
    unfold L
    positivity
  obtain ⟨m,S,hm,hpos,lower⟩ := uniform_pack_fiber (r := 1) hq (by decide) ht (by simpa using hk)
  have fr : (m:ℝ) = c*n := by
    rw [pow_one,line_scale_power (d := d) (by omega)] at hm
    apply (mul_left_inj' qp.ne').mp
    simpa only [Nat.mul_one,c,n,mul_assoc] using hm
  have jm : j ≤ m := by
    apply (Nat.cast_le (α := ℝ)).mp
    have cast : (j:ℝ) ≤ θ*n := Nat.floor_le (mul_nonneg hθ.le np.le)
    rw [fr]
    exact cast.trans (mul_le_mul_of_nonneg_right hc.le np.le)
  have count := choose_faces_upper hq (by omega : 1 ≤ d) (m-j)
  have main : L^m ≤ gkwLineMatchings q d θ * ((d:ℝ)^(m-j)*Real.exp n) := by
    have lo : L^m ≤ ((packFiber (r := 1) (m := m) S).ncard:ℝ) := by
      simpa only [Nat.choose_one_right, Nat.mul_one, Nat.reduceMul] using lower
    have sub : (packFiber (r := 1) (m := m) S).ncard ≤ (exactMatch q d 1 m).ncard :=
      Set.ncard_le_ncard (fun _ h => h.1)
    have trunc : ((exactMatch q d 1 m).ncard:ℝ) ≤
        ((exactMatch q d 1 j).ncard:ℝ)*((allFaces q d 1).card.choose (m-j):ℝ) := by
      exact_mod_cast truncate_count (q := q) (d := d) (r := 1) jm
    refine lo.trans ((Nat.cast_le.mpr sub).trans (trunc.trans ?_))
    rw [exact_line_count]
    exact mul_le_mul_of_nonneg_left count (by positivity)
  have count_pos : 0 < gkwLineMatchings q d θ := by
    have p := (pow_pos Lp m).trans_le main
    exact pos_of_mul_pos_left p (by positivity)
  refine ⟨count_pos,?_⟩
  have lb := Real.log_le_log (pow_pos Lp m) main
  rw [Real.log_pow,Real.log_mul count_pos.ne' (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp,
    Nat.cast_sub jm,fr] at lb
  apply (le_div_iff₀ (mul_pos np dp)).mpr
  calc
    _ = c*n*Real.log L-(c*n-(j:ℝ))*Real.log (d:ℝ)-n := by
      change (((j:ℝ)/n)+c*(Real.log L/Real.log d-1)-(Real.log (d:ℝ))⁻¹)*_ = _
      field_simp [np.ne',dp.ne']
      <;> ring
    _ ≤ _ := by linarith only [lb]

end CoordinatePacking
