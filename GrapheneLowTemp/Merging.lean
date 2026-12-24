import GrapheneLowTemp.Symmetry

/-! # The merging point `t₃ = t₁ + t₂`: the `T^{3/2}` law -/

open MeasureTheory Real Set Filter Topology

namespace GrapheneLowTemp

/-- The off-diagonal matrix element, up to sign, with momentum measured from the merging point
`(π, π)`. -/
noncomputable def mergedSum (t₁ t₂ : ℝ) (k : ℝ × ℝ) : ℂ :=
  ⟨t₁ * (1 - cos k.1) + t₂ * (1 - cos k.2), -(t₁ * sin k.1 + t₂ * sin k.2)⟩

lemma blochSum_shift (t₁ t₂ : ℝ) (k : ℝ × ℝ) :
    blochSum t₁ t₂ (t₁ + t₂) (k + (π, π)) = mergedSum t₁ t₂ k := by
  apply Complex.ext
  · rw [blochSum_re]; simp only [mergedSum, Prod.fst_add, Prod.snd_add, cos_add_pi]; ring
  · rw [blochSum_im]; simp only [mergedSum, Prod.fst_add, Prod.snd_add, sin_add_pi]; ring

lemma abs_sub_sin_le (x : ℝ) : |x - sin x| ≤ 2 * x ^ 2 := by
  by_cases h : |x| ≤ 1
  · have h1 := sin_bound h
    have h2 : |x| ^ 5 ≤ x ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_of_le_one (abs_nonneg x) h (by norm_num)
    have h3 : |x ^ 3| ≤ x ^ 2 := by
      rw [abs_pow, ← sq_abs x]; exact pow_le_pow_of_le_one (abs_nonneg x) h (by norm_num)
    rw [abs_le] at *
    constructor <;> nlinarith
  · push Not at h
    have h1 := abs_sub x (sin x)
    have h2 := abs_sin_le_one x
    rw [← sq_abs x]
    nlinarith

/-- Global lower bound on the cell in the two natural coordinates. -/
lemma merged_lower {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) {k : ℝ × ℝ} (hk : k ∈ cell) :
    (2 / π ^ 2) * (t₁ * k.1 ^ 2 + t₂ * k.2 ^ 2) ≤ ‖mergedSum t₁ t₂ k‖ ∧
      |t₁ * k.1 + t₂ * k.2| ≤ (1 + π ^ 2) * ‖mergedSum t₁ t₂ k‖ := by
  have hpi := pi_pos
  have c1 := cos_le_one_sub_mul_cos_sq (abs_le.2 hk.1)
  have c2 := cos_le_one_sub_mul_cos_sq (abs_le.2 hk.2)
  have hre := (le_abs_self _).trans (Complex.abs_re_le_norm (mergedSum t₁ t₂ k))
  have him := Complex.abs_im_le_norm (mergedSum t₁ t₂ k)
  simp only [mergedSum] at hre him ⊢
  set m := ‖(⟨t₁ * (1 - cos k.1) + t₂ * (1 - cos k.2), -(t₁ * sin k.1 + t₂ * sin k.2)⟩ : ℂ)‖
  have hq : (2 / π ^ 2) * (t₁ * k.1 ^ 2 + t₂ * k.2 ^ 2) ≤ m := by
    refine le_trans ?_ hre
    nlinarith [mul_le_mul_of_nonneg_left c1 h₁.le, mul_le_mul_of_nonneg_left c2 h₂.le]
  refine ⟨hq, ?_⟩
  have hq' : 2 * (t₁ * k.1 ^ 2 + t₂ * k.2 ^ 2) ≤ π ^ 2 * m := by
    have e : 2 * (t₁ * k.1 ^ 2 + t₂ * k.2 ^ 2)
        = π ^ 2 * ((2 / π ^ 2) * (t₁ * k.1 ^ 2 + t₂ * k.2 ^ 2)) := by field_simp
    rw [e]; gcongr
  rw [abs_neg] at him
  have s1 := abs_le.1 (abs_sub_sin_le k.1)
  have s2 := abs_le.1 (abs_sub_sin_le k.2)
  rw [abs_le] at him ⊢
  constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left s1.1 h₁.le, mul_le_mul_of_nonneg_left s1.2 h₁.le,
      mul_le_mul_of_nonneg_left s2.1 h₂.le, mul_le_mul_of_nonneg_left s2.2 h₂.le]

lemma tendsto_one_sub_cos {A : ℝ → ℝ} (hA : Continuous A) :
    Tendsto (fun τ => (1 - cos (τ * A τ)) / τ ^ 2) (𝓝[>] 0) (𝓝 (A 0 ^ 2 / 2)) := by
  have h0 : Tendsto (fun τ => |τ * A τ|) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun τ => |τ * A τ| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), |τ * A τ| ≤ 1 :=
    (h0.eventually (Iio_mem_nhds one_pos)).mono fun τ h => le_of_lt h
  have hsq : Tendsto (fun τ => A τ ^ 2 / 2) (𝓝[>] 0) (𝓝 (A 0 ^ 2 / 2)) :=
    ((hA.pow 2).div_const 2).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have herr : Tendsto (fun τ => τ ^ 2 * A τ ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun τ => τ ^ 2 * A τ ^ 4 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun τ => (1 - cos (τ * A τ)) / τ ^ 2 - A τ ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hsmall, self_mem_nhdsWithin] with τ h1 h2
    have hτ : (0 : ℝ) < τ := h2
    have h3 := cos_bound h1
    have e : (1 - cos (τ * A τ)) / τ ^ 2 - A τ ^ 2 / 2
        = -(cos (τ * A τ) - (1 - (τ * A τ) ^ 2 / 2)) / τ ^ 2 := by field_simp; ring
    rw [e, norm_div, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      div_le_iff₀ (by positivity)]
    refine h3.trans ?_
    rw [← abs_pow, abs_of_nonneg (by positivity)]
    nlinarith [show 0 ≤ (τ * A τ) ^ 4 by positivity]
  simpa using hd.add hsq

lemma tendsto_sub_sin {A : ℝ → ℝ} (hA : Continuous A) :
    Tendsto (fun τ => (τ * A τ - sin (τ * A τ)) / τ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun τ => |τ * A τ|) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun τ => |τ * A τ| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), |τ * A τ| ≤ 1 :=
    (h0.eventually (Iio_mem_nhds one_pos)).mono fun τ h => le_of_lt h
  have herr : Tendsto (fun τ => |τ * A τ| * A τ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun τ => |τ * A τ| * A τ ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ herr
  filter_upwards [hsmall, self_mem_nhdsWithin] with τ h1 h2
  have hτ : (0 : ℝ) < τ := h2
  have h3 := sin_bound h1
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ τ ^ 2),
    div_le_iff₀ (by positivity)]
  have e : |τ * A τ| * A τ ^ 2 * τ ^ 2 = |τ * A τ| ^ 3 := by
    rw [pow_succ' _ 2, sq_abs]; ring
  rw [e]
  have h4 : |τ * A τ| ^ 5 ≤ |τ * A τ| ^ 3 :=
    pow_le_pow_of_le_one (abs_nonneg _) h1 (by norm_num)
  have h5 : |(τ * A τ) ^ 3| = |τ * A τ| ^ 3 := abs_pow _ _
  have h6 := abs_le.1 h5.le
  have h7 := abs_le.1 h3
  have h8 : 0 ≤ |τ * A τ| ^ 3 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- The semi-Dirac limit in rescaled variables. -/
lemma merged_limit {φ : ℝ → ℝ} (hφ : IsThermalWeight φ) {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
    Tendsto (fun τ : ℝ => (∫ k in cell, φ (‖mergedSum t₁ t₂ k‖ / τ ^ 2)) / τ ^ 3) (𝓝[>] 0)
      (𝓝 (∫ q : ℝ × ℝ, φ √(q.1 ^ 2 + (t₁ * t₂ * (t₁ + t₂) / 2 * q.2 ^ 2) ^ 2))) := by
  have hpi := pi_pos
  obtain ⟨M, hM0, hM⟩ := hφ.decay
  set s := t₁ + t₂ with hs
  have hs0 : 0 < s := by positivity
  set γ := t₁ * t₂ * s / 2 with hγ
  have hγ0 : 0 < γ := by positivity
  have hcont : Continuous (mergedSum t₁ t₂) := by
    have : mergedSum t₁ t₂ = fun k => blochSum t₁ t₂ (t₁ + t₂) (k + (π, π)) := by
      funext k; rw [blochSum_shift]
    rw [this]; exact (continuous_blochSum _ _ _).comp (by fun_prop)
  set Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ q =>
    (τ ^ 2 / s * q.1 + τ * t₂ * q.2, τ ^ 2 / s * q.1 + -(τ * t₁) * q.2) with hΦ
  set G : ℝ → ℝ × ℝ → ℝ := fun τ =>
    cell.indicator (fun k => φ (‖mergedSum t₁ t₂ k‖ / τ ^ 2)) with hG
  have hGm : ∀ τ, Measurable (G τ) := fun τ =>
    (hφ.continuous.comp (hcont.norm.div_const _)).measurable.indicator measurableSet_cell
  have hu : ∀ τ q, t₁ * (Φ τ q).1 + t₂ * (Φ τ q).2 = τ ^ 2 * q.1 := by
    intro τ q; simp only [hΦ]; field_simp; rw [hs]; ring
  have hv : ∀ τ q, t₁ * (Φ τ q).1 ^ 2 + t₂ * (Φ τ q).2 ^ 2
      = τ ^ 4 * q.1 ^ 2 / s + 2 * γ * τ ^ 2 * q.2 ^ 2 := by
    intro τ q; simp only [hΦ, hγ]; field_simp; rw [hs]; ring
  refine Tendsto.congr' (f₁ := fun τ : ℝ => ∫ q, G τ (Φ τ q)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    have hdet : τ ^ 2 / s * -(τ * t₁) - τ * t₂ * (τ ^ 2 / s) = -τ ^ 3 := by
      field_simp; rw [hs]; ring
    have h := integral_comp_matrix (hGm τ) (a := τ ^ 2 / s) (b := τ * t₂) (c := τ ^ 2 / s)
      (d := -(τ * t₁)) (by rw [hdet]; exact neg_ne_zero.2 (by positivity))
    rw [hdet, abs_neg, abs_of_pos (by positivity)] at h
    simp only [hΦ]
    rw [h, hG]
    simp only
    rw [integral_indicator measurableSet_cell]
    ring
  set c := min 1 (min (1 / (1 + π ^ 2)) (4 * γ / π ^ 2)) with hc
  have hc0 : 0 < c := by simp only [hc, lt_min_iff]; refine ⟨one_pos, ?_, ?_⟩ <;> positivity
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ 1 / (1 + π ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ 4 * γ / π ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q : ℝ × ℝ => M / c ^ 4 * ((1 + q.1 ^ 2)⁻¹ * (1 + (q.2 ^ 2) ^ 2)⁻¹)) ?_ ?_
    (integrable_semi.const_mul _) ?_
  · exact Eventually.of_forall fun τ => ((hGm τ).comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    refine Eventually.of_forall fun q => ?_
    by_cases hq : Φ τ q ∈ cell
    · simp only [hG]
      rw [indicator_of_mem hq, Real.norm_of_nonneg (hφ.nonneg _)]
      obtain ⟨b1, b2⟩ := merged_lower h₁ h₂ hq
      rw [hu, abs_mul, abs_of_pos (by positivity)] at b2
      rw [hv] at b1
      set x := ‖mergedSum t₁ t₂ (Φ τ q)‖ / τ ^ 2 with hx
      have hxm : ‖mergedSum t₁ t₂ (Φ τ q)‖ = τ ^ 2 * x := by rw [hx]; field_simp
      rw [hxm] at b1 b2
      have hx0 : 0 ≤ x := by positivity
      have x1 : c * |q.1| ≤ x := by
        have h3 : |q.1| ≤ (1 + π ^ 2) * x := by
          have : τ ^ 2 * |q.1| ≤ τ ^ 2 * ((1 + π ^ 2) * x) := by linarith
          exact le_of_mul_le_mul_left this (by positivity)
        calc c * |q.1| ≤ 1 / (1 + π ^ 2) * ((1 + π ^ 2) * x) := by gcongr
          _ = x := by field_simp
      have x2 : c * q.2 ^ 2 ≤ x := by
        have h3 : 4 * γ / π ^ 2 * q.2 ^ 2 ≤ x := by
          have : τ ^ 2 * (4 * γ / π ^ 2 * q.2 ^ 2) ≤ τ ^ 2 * x := by
            refine le_trans ?_ b1
            have h5 : 0 ≤ 2 / π ^ 2 * (τ ^ 4 * q.1 ^ 2 / s) := by positivity
            have h6 : 2 / π ^ 2 * (τ ^ 4 * q.1 ^ 2 / s + 2 * γ * τ ^ 2 * q.2 ^ 2)
              = 2 / π ^ 2 * (τ ^ 4 * q.1 ^ 2 / s) + τ ^ 2 * (4 * γ / π ^ 2 * q.2 ^ 2) := by ring
            rw [h6]; linarith
          exact le_of_mul_le_mul_left this (by positivity)
        exact (mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)).trans h3
      refine (hM _ hx0).trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hM0
      rw [← mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
        ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have y1 : c ^ 2 * (1 + q.1 ^ 2) ≤ (1 + x) ^ 2 := by
        have : (c * |q.1|) ^ 2 ≤ x ^ 2 := by gcongr
        rw [mul_pow, sq_abs] at this
        nlinarith
      have y2 : c ^ 2 * (1 + (q.2 ^ 2) ^ 2) ≤ (1 + x) ^ 2 := by
        have : (c * q.2 ^ 2) ^ 2 ≤ x ^ 2 := by gcongr
        rw [mul_pow] at this
        nlinarith
      calc c ^ 4 * ((1 + q.1 ^ 2) * (1 + (q.2 ^ 2) ^ 2))
          = (c ^ 2 * (1 + q.1 ^ 2)) * (c ^ 2 * (1 + (q.2 ^ 2) ^ 2)) := by ring
        _ ≤ (1 + x) ^ 2 * (1 + x) ^ 2 := by gcongr
        _ = (1 + x) ^ 4 := by ring
    · simp only [hG]
      rw [indicator_of_notMem hq, norm_zero]
      positivity
  · refine Eventually.of_forall fun q => ?_
    set A : ℝ → ℝ := fun τ => t₂ * q.2 + τ * (q.1 / s) with hA
    set B : ℝ → ℝ := fun τ => -t₁ * q.2 + τ * (q.1 / s) with hB
    have hAc : Continuous A := by fun_prop
    have hBc : Continuous B := by fun_prop
    have hΦ1 : ∀ τ, (Φ τ q).1 = τ * A τ := fun τ => by simp only [hΦ, hA]; ring
    have hΦ2 : ∀ τ, (Φ τ q).2 = τ * B τ := fun τ => by simp only [hΦ, hB]; ring
    have hre : Tendsto (fun τ => (mergedSum t₁ t₂ (Φ τ q)).re / τ ^ 2) (𝓝[>] 0)
        (𝓝 (γ * q.2 ^ 2)) := by
      have h := ((tendsto_one_sub_cos hAc).const_mul t₁).add
        ((tendsto_one_sub_cos hBc).const_mul t₂)
      have e : t₁ * (A 0 ^ 2 / 2) + t₂ * (B 0 ^ 2 / 2) = γ * q.2 ^ 2 := by
        simp only [hA, hB, hγ, hs]; ring
      rw [e] at h
      refine h.congr fun τ => ?_
      simp only [mergedSum, hΦ1, hΦ2]; ring
    have him : Tendsto (fun τ => (mergedSum t₁ t₂ (Φ τ q)).im / τ ^ 2) (𝓝[>] 0) (𝓝 (-q.1)) := by
      have h := (((tendsto_sub_sin hAc).const_mul t₁).add
        ((tendsto_sub_sin hBc).const_mul t₂)).add_const (-q.1)
      simp only [mul_zero, zero_add] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ' : (0 : ℝ) < τ := hτ
      have h3 := hu τ q
      rw [hΦ1, hΦ2] at h3
      simp only [mergedSum, hΦ1, hΦ2]
      field_simp
      linarith
    have hn : Tendsto (fun τ => ‖mergedSum t₁ t₂ (Φ τ q)‖ / τ ^ 2) (𝓝[>] 0)
        (𝓝 √(q.1 ^ 2 + (γ * q.2 ^ 2) ^ 2)) := by
      have h := ((him.pow 2).add (hre.pow 2)).sqrt
      rw [neg_sq] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ' : (0 : ℝ) < τ := hτ
      rw [Complex.norm_eq_sqrt_sq_add_sq, div_pow, div_pow, ← add_div, sqrt_div' _ (by positivity),
        sqrt_sq (by positivity), add_comm]
    refine ((hφ.continuous.tendsto _).comp hn).congr' ?_
    have hmem : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Φ τ q ∈ cell := by
      have h1 : Continuous fun τ : ℝ => Φ τ q := by simp only [hΦ]; fun_prop
      have h2 := h1.tendsto 0
      have h3 : Φ 0 q = 0 := by simp [hΦ]
      rw [h3] at h2
      refine (h2.mono_left nhdsWithin_le_nhds).eventually ?_
      exact prod_mem_nhds (Icc_mem_nhds (by simpa using hpi) hpi)
        (Icc_mem_nhds (by simpa using hpi) hpi)
    filter_upwards [hmem] with τ hτ
    simp only [hG, Function.comp, indicator_of_mem hτ]

/-- **Merging point, any thermal weight.** The momentum integral of `φ(ε(k)/T)` is asymptotic to a
constant times `(∫₀^∞ √x φ(x) dx) T^{3/2}`. The hoppings enter only through a prefactor that does
not depend on `φ`. -/
theorem merging_average {φ : ℝ → ℝ} (hφ : IsThermalWeight φ) {t₁ t₂ : ℝ}
    (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
    Tendsto (fun T => (∫ k in cell, φ (bandEnergy t₁ t₂ (t₁ + t₂) k / T)) / T ^ (3 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 ((√(t₁ * t₂ * (t₁ + t₂) / 2))⁻¹ * ((∫ r in Ioi (0 : ℝ), r ^ (1 / 2 : ℝ) * φ r)
        * (√π * Gamma (1 / 4) / Gamma (3 / 4))))) := by
  obtain ⟨M, hM0, hM⟩ := hφ.decay
  set γ := t₁ * t₂ * (t₁ + t₂) / 2 with hγ
  have hγ0 : 0 < γ := by positivity
  have hscale : ∫ q : ℝ × ℝ, φ √(q.1 ^ 2 + (γ * q.2 ^ 2) ^ 2)
      = (√γ)⁻¹ * ∫ q : ℝ × ℝ, φ √(q.1 ^ 2 + (q.2 ^ 2) ^ 2) := by
    have h := integral_comp_matrix
      (φ := fun q : ℝ × ℝ => φ √(q.1 ^ 2 + (q.2 ^ 2) ^ 2))
      (hφ.continuous.comp (by fun_prop)).measurable
      (a := 1) (b := 0) (c := 0) (d := √γ) (by simpa using (sqrt_pos.2 hγ0).ne')
    rw [show (1 : ℝ) * √γ - 0 * 0 = √γ by ring, abs_of_pos (sqrt_pos.2 hγ0)] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [one_mul, zero_mul, add_zero, zero_add, mul_pow, sq_sqrt hγ0.le]
  have hsqrt : Tendsto (fun T : ℝ => √T) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with T hT using sqrt_pos.2 hT
  have h := (merged_limit hφ h₁ h₂).comp hsqrt
  rw [← hγ, hscale, semi_polar hφ.continuous (M := M)
    (fun r hr => by rw [abs_of_nonneg (hφ.nonneg r)]; exact hM r hr), angular_eq] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' : (0 : ℝ) < T := hT
  have h3 : √T ^ 3 = T ^ (3 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hT'.le]; norm_num
  have hc : Continuous fun k => φ (bandEnergy t₁ t₂ (t₁ + t₂) k / T) :=
    hφ.continuous.comp ((continuous_bandEnergy _ _ _).div_const T)
  rw [← integral_cell_shift hc
    (fun x y => by simp only [bandEnergy_period₁]) (fun x y => by simp only [bandEnergy_period₂])
    (π, π)]
  simp only [Function.comp, bandEnergy, blochSum_shift, sq_sqrt hT'.le, h3]

/-- **Merging point.** If the strongest hopping equals the sum of the other two, the two Dirac
points have merged and `C(T) / T^{3/2}` converges to an explicit positive constant. -/
theorem specificHeat_merging {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
    Tendsto (fun T => specificHeat t₁ t₂ (t₁ + t₂) T / T ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 ((1 - 2 ^ (-(3 / 2) : ℝ)) * Gamma (7 / 2) * zetaSum (5 / 2)
        * (√π * Gamma (1 / 4) / Gamma (3 / 4)) / (π ^ 2 * √(t₁ * t₂ * (t₁ + t₂) / 2)))) := by
  have h := (merging_average isThermalWeight_kernel h₁ h₂).const_mul (π ^ 2)⁻¹
  rw [integral_sqrt_mul_kernel] at h
  set γ := t₁ * t₂ * (t₁ + t₂) / 2
  have hval : (π ^ 2)⁻¹ * ((√γ)⁻¹ * ((1 - 2 ^ (-(3 / 2) : ℝ)) * (Gamma (7 / 2) * zetaSum (5 / 2))
      * (√π * Gamma (1 / 4) / Gamma (3 / 4))))
      = (1 - 2 ^ (-(3 / 2) : ℝ)) * Gamma (7 / 2) * zetaSum (5 / 2)
        * (√π * Gamma (1 / 4) / Gamma (3 / 4)) / (π ^ 2 * √γ) := by
    rw [div_eq_mul_inv _ (π ^ 2 * √γ), mul_inv]; ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [specificHeat_eq _ _ _ hT, mul_div_assoc]

end GrapheneLowTemp
