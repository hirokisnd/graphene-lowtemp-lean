import GrapheneLowTemp.Symmetry

/-! # The gapped phase `t₃ > t₁ + t₂`: activated behaviour -/

open MeasureTheory Real Set Filter Topology

namespace GrapheneLowTemp

lemma gap_le_bandEnergy {t₁ t₂ t₃ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (h₃ : 0 ≤ t₃) (k : ℝ × ℝ) :
    t₃ - t₁ - t₂ ≤ bandEnergy t₁ t₂ t₃ k := by
  have n1 : ‖(t₁ : ℂ) * Complex.exp (k.1 * Complex.I)‖ = t₁ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg h₁]
  have n2 : ‖(t₂ : ℂ) * Complex.exp (k.2 * Complex.I)‖ = t₂ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg h₂]
  have n3 : ‖(t₃ : ℂ)‖ = t₃ := Complex.norm_of_nonneg h₃
  have h := norm_sub_le (blochSum t₁ t₂ t₃ k)
    (t₁ * Complex.exp (k.1 * Complex.I) + t₂ * Complex.exp (k.2 * Complex.I))
  have h' := norm_add_le ((t₁ : ℂ) * Complex.exp (k.1 * Complex.I))
    (t₂ * Complex.exp (k.2 * Complex.I))
  have e : blochSum t₁ t₂ t₃ k
      - (t₁ * Complex.exp (k.1 * Complex.I) + t₂ * Complex.exp (k.2 * Complex.I)) = t₃ := by
    rw [blochSum]; ring
  rw [e, n3] at h
  rw [n1, n2] at h'
  rw [bandEnergy]
  linarith

/-- The gap is attained at `(π, π)`. -/
lemma bandEnergy_pi {t₁ t₂ t₃ : ℝ} (h : t₁ + t₂ ≤ t₃) :
    bandEnergy t₁ t₂ t₃ (π, π) = t₃ - t₁ - t₂ := by
  have e : blochSum t₁ t₂ t₃ (π, π) = ((t₃ - t₁ - t₂ : ℝ) : ℂ) := by
    simp only [blochSum, Complex.exp_pi_mul_I]; push_cast; ring
  rw [bandEnergy, e, Complex.norm_of_nonneg (by linarith)]

lemma activated_antitone {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y ^ 2 * exp (-y) ≤ x ^ 2 * exp (-x) := by
  have h1 : y ≤ x * exp ((y - x) / 2) := by
    have h2 := add_one_le_exp ((y - x) / 2)
    nlinarith [exp_pos ((y - x) / 2)]
  have h3 : exp (-x) = exp ((y - x) / 2) ^ 2 * exp (-y) := by
    rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
  rw [h3, ← mul_assoc, ← mul_pow]
  have : 0 ≤ y := by linarith
  gcongr

lemma volume_cell : (volume : Measure (ℝ × ℝ)).real cell = (2 * π) ^ 2 := by
  have hpi := pi_pos
  rw [Measure.real, cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- **Gapped phase, explicit bound.** Once `T` is below half the gap `Δ = t₃ - t₁ - t₂`, the
specific heat is at most `4 (Δ/T)² exp(-Δ/T)`. -/
theorem specificHeat_gapped_le {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂)
    {T : ℝ} (hT : 0 < T) (hT2 : 2 * T ≤ t₃ - t₁ - t₂) :
    specificHeat t₁ t₂ t₃ T
      ≤ 4 * ((t₃ - t₁ - t₂) / T) ^ 2 * exp (-((t₃ - t₁ - t₂) / T)) := by
  have hpi := pi_pos
  set D := t₃ - t₁ - t₂ with hD
  have hx : 2 ≤ D / T := by rw [le_div_iff₀ hT]; linarith
  have hb : ∀ k ∈ cell, ‖kernel (bandEnergy t₁ t₂ t₃ k / T)‖ ≤ (D / T) ^ 2 * exp (-(D / T)) := by
    intro k _
    rw [Real.norm_of_nonneg (kernel_nonneg _)]
    refine (kernel_le _).trans (activated_antitone hx ?_)
    have := gap_le_bandEnergy h₁.le h₂.le (by linarith : 0 ≤ t₃) k
    gcongr
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure (ℝ × ℝ)))
    isCompact_cell.measure_lt_top hb
  rw [volume_cell] at h1
  rw [specificHeat_eq _ _ _ hT]
  have h2 := (le_abs_self _).trans h1
  calc (π ^ 2)⁻¹ * ∫ k in cell, kernel (bandEnergy t₁ t₂ t₃ k / T)
      ≤ (π ^ 2)⁻¹ * ((D / T) ^ 2 * exp (-(D / T)) * (2 * π) ^ 2) := by gcongr
    _ = _ := by field_simp; ring

/-- Matching lower bound: activation energies above the gap are too large. -/
lemma specificHeat_gapped_ge {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h : t₁ + t₂ < t₃)
    {η : ℝ} (hη : 0 < η) : ∃ c > 0, ∀ T > 0, T ≤ t₃ - t₁ - t₂ →
      c * exp (-((t₃ - t₁ - t₂ + η) / T)) ≤ specificHeat t₁ t₂ t₃ T := by
  have hpi := pi_pos
  set D := t₃ - t₁ - t₂ with hD
  have hcont := continuous_bandEnergy t₁ t₂ t₃
  set V : Set (ℝ × ℝ) := (Ioo (-π) π ×ˢ Ioo (-π) π) ∩ {k | bandEnergy t₁ t₂ t₃ k < D + η} with hV
  have hVo : IsOpen V := (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt hcont continuous_const)
  have hVc : V ⊆ cell := fun k hk => prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hk.1
  have hVn : V.Nonempty := by
    have hcl : ((π, π) : ℝ × ℝ) ∈ closure (Ioo (-π) π ×ˢ Ioo (-π) π) := by
      rw [closure_prod_eq, closure_Ioo (by linarith)]
      exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
    have hmem : ((π, π) : ℝ × ℝ) ∈ {k | bandEnergy t₁ t₂ t₃ k < D + η} := by
      simp only [mem_ofPred_eq, bandEnergy_pi h.le]; linarith
    obtain ⟨k, hk1, hk2⟩ := mem_closure_iff.1 hcl _ (isOpen_lt hcont continuous_const) hmem
    exact ⟨k, hk2, hk1⟩
  have hVf : volume V < ⊤ := (measure_mono hVc).trans_lt isCompact_cell.measure_lt_top
  have hVp : 0 < (volume : Measure (ℝ × ℝ)).real V :=
    ENNReal.toReal_pos (hVo.measure_pos volume hVn).ne' hVf.ne
  refine ⟨(π ^ 2)⁻¹ * (1 / 4 * (volume : Measure (ℝ × ℝ)).real V), by positivity, ?_⟩
  intro T hT hTD
  have hkc : Continuous fun k => kernel (bandEnergy t₁ t₂ t₃ k / T) :=
    continuous_kernel.comp (hcont.div_const T)
  have hkint : IntegrableOn (fun k => kernel (bandEnergy t₁ t₂ t₃ k / T)) cell :=
    hkc.continuousOn.integrableOn_compact isCompact_cell
  have hpt : ∀ k ∈ V, 1 / 4 * exp (-((D + η) / T)) ≤ kernel (bandEnergy t₁ t₂ t₃ k / T) := by
    intro k hk
    have hk2 : bandEnergy t₁ t₂ t₃ k ≤ D + η := le_of_lt hk.2
    have hk3 : 1 ≤ bandEnergy t₁ t₂ t₃ k / T := by
      rw [le_div_iff₀ hT]
      have := gap_le_bandEnergy h₁.le h₂.le (by linarith : 0 ≤ t₃) k
      linarith
    refine le_trans ?_ (le_kernel (by linarith))
    have h1 : exp (-((D + η) / T)) ≤ exp (-(bandEnergy t₁ t₂ t₃ k / T)) := by gcongr
    have h2 : 1 ≤ (bandEnergy t₁ t₂ t₃ k / T) ^ 2 := one_le_pow₀ hk3
    nlinarith [exp_pos (-(bandEnergy t₁ t₂ t₃ k / T))]
  have h1 : (volume : Measure (ℝ × ℝ)).real V * (1 / 4 * exp (-((D + η) / T)))
      ≤ ∫ k in V, kernel (bandEnergy t₁ t₂ t₃ k / T) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const hVf.ne) (hkint.mono_set hVc)
      hVo.measurableSet hpt
  have h2 : ∫ k in V, kernel (bandEnergy t₁ t₂ t₃ k / T)
      ≤ ∫ k in cell, kernel (bandEnergy t₁ t₂ t₃ k / T) :=
    setIntegral_mono_set hkint (Eventually.of_forall fun k => kernel_nonneg _)
      hVc.eventuallySubset
  rw [specificHeat_eq _ _ _ hT, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- **Gapped phase, exact activation energy.** `T log C(T) → -Δ`, with `Δ = t₃ - t₁ - t₂`. -/
theorem specificHeat_gapped_log {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h : t₁ + t₂ < t₃) :
    Tendsto (fun T => T * log (specificHeat t₁ t₂ t₃ T)) (𝓝[>] 0) (𝓝 (-(t₃ - t₁ - t₂))) := by
  set D := t₃ - t₁ - t₂ with hD
  have hD0 : 0 < D := by linarith
  have hid : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hTlog : Tendsto (fun T : ℝ => T * log T) (𝓝[>] 0) (𝓝 0) := by
    have := continuous_mul_log.tendsto 0
    simp only [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ T in 𝓝[>] (0 : ℝ), T < D / 2 :=
    hid.eventually (Iio_mem_nhds (by positivity))
  rw [tendsto_order]
  constructor
  · intro a ha
    set η := (-D - a) / 2 with hη
    have hη0 : 0 < η := by rw [hη]; linarith
    obtain ⟨c, hc, hlow⟩ := specificHeat_gapped_ge h₁ h₂ h hη0
    have hlim : Tendsto (fun T : ℝ => T * log c - (D + η)) (𝓝[>] 0) (𝓝 (-(D + η))) := by
      have := (hid.mul_const (log c)).sub_const (D + η)
      simpa using this
    filter_upwards [hlim.eventually (Ioi_mem_nhds (show a < -(D + η) by linarith)), hsmall,
      self_mem_nhdsWithin] with T hT1 hT2 hT3
    have hT : (0 : ℝ) < T := hT3
    have h3 := log_le_log (by positivity) (hlow T hT (by linarith))
    rw [log_mul hc.ne' (exp_pos _).ne', log_exp] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hT.le
    have e : T * (log c + -((D + η) / T)) = T * log c - (D + η) := by field_simp; ring
    rw [e] at h4
    exact lt_of_lt_of_le hT1 h4
  · intro a ha
    obtain ⟨c, hc, hlow⟩ := specificHeat_gapped_ge h₁ h₂ h one_pos
    have hlim : Tendsto (fun T : ℝ => T * log 4 + 2 * (T * log D - T * log T) - D) (𝓝[>] 0)
        (𝓝 (-D)) := by
      have := ((hid.mul_const (log 4)).add
        (((hid.mul_const (log D)).sub hTlog).const_mul 2)).sub_const D
      simpa using this
    filter_upwards [hlim.eventually (Iio_mem_nhds ha), hsmall, self_mem_nhdsWithin]
      with T hT1 hT2 hT3
    have hT : (0 : ℝ) < T := hT3
    have hpos : 0 < specificHeat t₁ t₂ t₃ T :=
      lt_of_lt_of_le (by positivity) (hlow T hT (by linarith))
    have h3 := log_le_log hpos (specificHeat_gapped_le h₁ h₂ hT (by linarith))
    rw [← hD, log_mul (by positivity) (exp_pos _).ne', log_exp, log_mul (by norm_num)
      (by positivity), log_pow, log_div hD0.ne' hT.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hT.le
    have e : T * (log 4 + ((2 : ℕ) : ℝ) * (log D - log T) + -(D / T))
        = T * log 4 + 2 * (T * log D - T * log T) - D := by push_cast; field_simp; ring
    rw [e] at h4
    exact lt_of_le_of_lt h4 hT1

end GrapheneLowTemp
