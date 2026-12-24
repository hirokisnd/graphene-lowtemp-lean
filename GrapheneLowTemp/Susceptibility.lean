import GrapheneLowTemp.Corollaries

/-! # Spin susceptibility, and its ratio to the specific heat -/

open MeasureTheory Real Set Filter Topology

namespace GrapheneLowTemp

/-- Spin magnetisation per unit cell in a Zeeman field `h` (in units where the magnetic moment of
the electron is 1, so that a spin `±1` level at `E` moves to `E ∓ h`), at zero chemical
potential. -/
noncomputable def magnetization (t₁ t₂ t₃ T h : ℝ) : ℝ :=
  ((2 * π) ^ 2)⁻¹ * ∫ k in cell,
    ((fermi ((bandEnergy t₁ t₂ t₃ k - h) / T) + fermi ((-bandEnergy t₁ t₂ t₃ k - h) / T))
      - (fermi ((bandEnergy t₁ t₂ t₃ k + h) / T) + fermi ((-bandEnergy t₁ t₂ t₃ k + h) / T)))

/-- Zero-field spin (Pauli) susceptibility per unit cell. -/
noncomputable def spinSusceptibility (t₁ t₂ t₃ T : ℝ) : ℝ :=
  deriv (magnetization t₁ t₂ t₃ T) 0

/-- Minus the derivative of the Fermi function. -/
noncomputable def spinWeight (x : ℝ) : ℝ := exp x / (exp x + 1) ^ 2

lemma kernel_eq (x : ℝ) : kernel x = x ^ 2 * spinWeight x := rfl

lemma spinWeight_pos (x : ℝ) : 0 < spinWeight x := by unfold spinWeight; positivity

lemma spinWeight_neg (x : ℝ) : spinWeight (-x) = spinWeight x := by
  unfold spinWeight
  rw [exp_neg]
  have := exp_pos x
  field_simp
  ring

lemma spinWeight_le_one (x : ℝ) : spinWeight x ≤ 1 := by
  unfold spinWeight
  rw [div_le_one (by positivity)]
  nlinarith [exp_pos x]

lemma continuous_spinWeight : Continuous spinWeight := by
  unfold spinWeight
  exact continuous_exp.div₀ ((continuous_exp.add continuous_const).pow 2)
    fun x => (by positivity : (exp x + 1) ^ 2 ≠ 0)

lemma isThermalWeight_spinWeight : IsThermalWeight spinWeight := by
  refine ⟨continuous_spinWeight, fun x => (spinWeight_pos x).le, 100, by norm_num, fun x hx => ?_⟩
  have h := pow_div_factorial_le_exp (x := 1 + x) (by linarith) 4
  have h2 : exp (1 + x) = exp 1 * exp x := exp_add 1 x
  have h3 : exp 1 < 2.7182818286 := exp_one_lt_d9
  have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h2, h4, div_le_iff₀ (by norm_num)] at h
  have hE := exp_pos x
  unfold spinWeight
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (1 + x) ^ 4 ≤ 100 * exp x := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 hE.le]

lemma hasDerivAt_fermi (x : ℝ) : HasDerivAt fermi (-spinWeight x) x := by
  have h := ((hasDerivAt_exp x).add_const 1).inv (by positivity)
  unfold fermi spinWeight
  simp only [one_div]
  exact h.congr_deriv (by ring)

theorem spinSusceptibility_eq (t₁ t₂ t₃ : ℝ) {T : ℝ} (hT : 0 < T) :
    spinSusceptibility t₁ t₂ t₃ T
      = (π ^ 2)⁻¹ * (∫ k in cell, spinWeight (bandEnergy t₁ t₂ t₃ k / T)) / T := by
  have hc := continuous_bandEnergy t₁ t₂ t₃
  set e := bandEnergy t₁ t₂ t₃ with he
  have d1 : ∀ E h : ℝ, HasDerivAt (fun h => fermi ((E - h) / T)) (spinWeight ((E - h) / T) / T) h :=
    fun E h => by
      have h1 : HasDerivAt (fun h : ℝ => (E - h) / T) (-1 / T) h :=
        ((hasDerivAt_id' h).const_sub E).div_const T
      exact ((hasDerivAt_fermi _).comp h h1).congr_deriv (by ring)
  have d2 : ∀ E h : ℝ, HasDerivAt (fun h => fermi ((E + h) / T))
      (-(spinWeight ((E + h) / T) / T)) h := fun E h => by
    have h1 : HasDerivAt (fun h : ℝ => (E + h) / T) (1 / T) h :=
      ((hasDerivAt_id' h).const_add E).div_const T
    exact ((hasDerivAt_fermi _).comp h h1).congr_deriv (by ring)
  have cF : ∀ h : ℝ, Continuous fun k => (fermi ((e k - h) / T) + fermi ((-e k - h) / T))
      - (fermi ((e k + h) / T) + fermi ((-e k + h) / T)) := fun h =>
    ((continuous_fermi.comp ((hc.sub continuous_const).div_const T)).add
      (continuous_fermi.comp ((hc.neg.sub continuous_const).div_const T))).sub
    ((continuous_fermi.comp ((hc.add continuous_const).div_const T)).add
      (continuous_fermi.comp ((hc.neg.add continuous_const).div_const T)))
  have cw : ∀ s h : ℝ, Continuous fun k => spinWeight ((s * e k + h) / T) := fun s h =>
    continuous_spinWeight.comp (((continuous_const.mul hc).add continuous_const).div_const T)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict cell)
    (F := fun h k => (fermi ((e k - h) / T) + fermi ((-e k - h) / T))
      - (fermi ((e k + h) / T) + fermi ((-e k + h) / T)))
    (F' := fun h k => (spinWeight ((e k - h) / T) / T + spinWeight ((-e k - h) / T) / T)
      - (-(spinWeight ((e k + h) / T) / T) + -(spinWeight ((-e k + h) / T) / T)))
    (bound := fun _ => 4 / T) (x₀ := 0) univ_mem
    (Eventually.of_forall fun h => (cF h).aestronglyMeasurable)
    ((cF 0).continuousOn.integrableOn_compact isCompact_cell)
    (by
      have := (((cw 1 0).div_const T).add ((cw (-1) 0).div_const T)).sub
        (((cw 1 0).div_const T).neg.add ((cw (-1) 0).div_const T).neg)
      simp only [one_mul, neg_mul, add_zero] at this
      simp only [sub_zero, add_zero]
      exact this.aestronglyMeasurable)
    (Eventually.of_forall fun k h _ => by
      have b : ∀ x, 0 ≤ spinWeight x / T ∧ spinWeight x / T ≤ 1 / T := fun x =>
        ⟨div_nonneg (spinWeight_pos x).le hT.le,
          div_le_div_of_nonneg_right (spinWeight_le_one x) hT.le⟩
      have b1 := b ((e k - h) / T)
      have b2 := b ((-e k - h) / T)
      have b3 := b ((e k + h) / T)
      have b4 := b ((-e k + h) / T)
      have e4 : 4 / T = 4 * (1 / T) := by ring
      rw [Real.norm_of_nonneg (by linarith), e4]
      linarith)
    (continuousOn_const.integrableOn_compact isCompact_cell)
    (Eventually.of_forall fun k h _ => ((d1 _ h).add (d1 _ h)).sub ((d2 _ h).add (d2 _ h)))
  have h' : HasDerivAt (magnetization t₁ t₂ t₃ T) _ 0 := h.2.const_mul ((2 * π) ^ 2)⁻¹
  rw [spinSusceptibility, h'.deriv]
  have e2 : ∀ k, (spinWeight ((e k - 0) / T) / T + spinWeight ((-e k - 0) / T) / T)
      - (-(spinWeight ((e k + 0) / T) / T) + -(spinWeight ((-e k + 0) / T) / T))
      = 4 / T * spinWeight (e k / T) := by
    intro k
    rw [sub_zero, sub_zero, add_zero, add_zero, neg_div, spinWeight_neg]; ring
  simp only [e2]
  rw [integral_const_mul]
  have := pi_pos
  field_simp
  ring

lemma integral_mul_spinWeight : ∫ x in Ioi (0 : ℝ), x * spinWeight x = log 2 := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt
      (fun x => -(x * (exp x + 1)⁻¹) - log (1 + exp (-x))) (x * spinWeight x) x := by
    intro x _
    have hE := exp_pos x
    have h1 := (hasDerivAt_id' x).mul (((hasDerivAt_exp x).add_const 1).inv (by positivity))
    have h2 := (((hasDerivAt_neg x).exp).const_add 1).log (by positivity)
    refine (h1.neg.sub h2).congr_deriv ?_
    simp only [Pi.inv_apply]
    unfold spinWeight
    rw [exp_neg]
    field_simp
    ring
  have hl : Tendsto (fun x : ℝ => -(x * (exp x + 1)⁻¹) - log (1 + exp (-x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * (exp x + 1)⁻¹) atTop (𝓝 0) := by
      have h2 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [eventually_ge_atTop 0] with x hx using by positivity
      · filter_upwards [eventually_ge_atTop 0] with x hx
        rw [pow_one, exp_neg]
        gcongr
        linarith
    have h3 : Tendsto (fun x : ℝ => log (1 + exp (-x))) atTop (𝓝 0) := by
      have h4 : Tendsto (fun x : ℝ => 1 + exp (-x)) atTop (𝓝 1) := by
        simpa using (tendsto_exp_neg_atTop_nhds_zero).const_add 1
      simpa using h4.log one_ne_zero
    simpa using h1.neg.sub h3
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun x hx => mul_nonneg (le_of_lt hx) (spinWeight_pos x).le) hl]
  norm_num

/-- **Semimetal phase.** The spin susceptibility vanishes linearly: `χ(T) / T → 2 log 2 / (π S)`,
with the same triangle area `S` as in `specificHeat_semimetal`. -/
theorem spinSusceptibility_semimetal {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (h₁₂ : t₃ < t₁ + t₂) (h₂₃ : t₁ < t₂ + t₃) (h₁₃ : t₂ < t₁ + t₃) :
    Tendsto (fun T => spinSusceptibility t₁ t₂ t₃ T / T) (𝓝[>] 0)
      (𝓝 (2 * log 2 / (π * triangleArea t₁ t₂ t₃))) := by
  have h := (semimetal_average isThermalWeight_spinWeight h₁ h₂ h₃ h₁₂ h₂₃ h₁₃).const_mul
    (π ^ 2)⁻¹
  rw [integral_mul_spinWeight] at h
  have e : (π ^ 2)⁻¹ * (2 * π / triangleArea t₁ t₂ t₃ * log 2)
      = 2 * log 2 / (π * triangleArea t₁ t₂ t₃) := by
    have := pi_pos
    rw [div_mul_eq_mul_div, ← mul_div_assoc, mul_comm π (triangleArea _ _ _),
      ← div_div, div_right_comm]
    congr 1
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' : (0 : ℝ) < T := hT
  rw [spinSusceptibility_eq _ _ _ hT']
  field_simp

/-- **Merging point.** `χ(T) / √T` converges to a positive constant. -/
theorem spinSusceptibility_merging {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
    Tendsto (fun T => spinSusceptibility t₁ t₂ (t₁ + t₂) T / T ^ (1 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 ((π ^ 2)⁻¹ * ((√(t₁ * t₂ * (t₁ + t₂) / 2))⁻¹
        * ((∫ r in Ioi (0 : ℝ), r ^ (1 / 2 : ℝ) * spinWeight r)
        * (√π * Gamma (1 / 4) / Gamma (3 / 4)))))) := by
  refine ((merging_average isThermalWeight_spinWeight h₁ h₂).const_mul (π ^ 2)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' : (0 : ℝ) < T := hT
  rw [spinSusceptibility_eq _ _ _ hT', show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    rpow_add_one hT'.ne']
  have : 0 < T ^ (1 / 2 : ℝ) := by positivity
  field_simp

lemma average_ratio (t₁ t₂ t₃ : ℝ) {T : ℝ} (hT : 0 < T) :
    specificHeat t₁ t₂ t₃ T / (T * spinSusceptibility t₁ t₂ t₃ T)
      = (∫ k in cell, kernel (bandEnergy t₁ t₂ t₃ k / T))
        / ∫ k in cell, spinWeight (bandEnergy t₁ t₂ t₃ k / T) := by
  rw [specificHeat_eq _ _ _ hT, spinSusceptibility_eq _ _ _ hT, mul_div_cancel₀ _ hT.ne',
    mul_div_mul_left _ _ (by have := pi_pos; positivity)]

/-- **A universal ratio in the semimetal phase.** `C / (T χ) → 9 ζ(3) / (2 log 2)` for every choice
of hoppings: neither the strength nor the anisotropy of the bonds matters. -/
theorem ratio_semimetal {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (h₁₂ : t₃ < t₁ + t₂) (h₂₃ : t₁ < t₂ + t₃) (h₁₃ : t₂ < t₁ + t₃) :
    Tendsto (fun T => specificHeat t₁ t₂ t₃ T / (T * spinSusceptibility t₁ t₂ t₃ T)) (𝓝[>] 0)
      (𝓝 (9 * zetaSum 3 / (2 * log 2))) := by
  obtain ⟨K, hKi, -, -, harea⟩ := exists_dirac_point h₁ h₂ h₃ h₁₂ h₂₃ h₁₃
  have hS : 0 < triangleArea t₁ t₂ t₃ := by
    have : 0 < t₁ * t₃ * sin K.1 :=
      mul_pos (mul_pos h₁ h₃) (sin_pos_of_pos_of_lt_pi hKi.1.1 hKi.1.2)
    linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hpi := pi_pos
  have h := (semimetal_average isThermalWeight_kernel h₁ h₂ h₃ h₁₂ h₂₃ h₁₃).div
    (semimetal_average isThermalWeight_spinWeight h₁ h₂ h₃ h₁₂ h₂₃ h₁₃)
    (by rw [integral_mul_spinWeight]; positivity)
  rw [integral_mul_spinWeight, integral_mul_kernel, mul_div_mul_left _ _ (by positivity)] at h
  rw [show 9 * zetaSum 3 / (2 * log 2) = 9 / 2 * zetaSum 3 / log 2 by field_simp]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' : (0 : ℝ) < T := hT
  rw [average_ratio _ _ _ hT']
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hT'.ne') _ _

lemma integral_sqrt_mul_spinWeight_pos :
    0 < ∫ r in Ioi (0 : ℝ), r ^ (1 / 2 : ℝ) * spinWeight r := by
  have hi : IntegrableOn (fun r : ℝ => r ^ (1 / 2 : ℝ) * spinWeight r) (Ioi 0) := by
    have h0 : IntegrableOn (fun r : ℝ => r ^ (1 / 2 : ℝ) * exp (-r)) (Ioi 0) := by
      have := GammaIntegral_convergent (s := 3 / 2) (by norm_num)
      refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
      simp only
      rw [mul_comm]; norm_num
    refine h0.mono' ((by fun_prop : Measurable fun r : ℝ => r ^ (1 / 2 : ℝ)).mul
      continuous_spinWeight.measurable).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    have hr' : (0 : ℝ) < r := hr
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (spinWeight_pos r).le)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold spinWeight
    have hE := exp_pos r
    rw [exp_neg, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hE]
    nlinarith
  rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hi]
  · have : Function.support (fun r : ℝ => r ^ (1 / 2 : ℝ) * spinWeight r) ∩ Ioi 0 = Ioi 0 := by
      refine inter_eq_right.2 fun r hr => ?_
      have hr' : (0 : ℝ) < r := hr
      exact (mul_pos (by positivity) (spinWeight_pos r)).ne'
    rw [this, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    have hr' : (0 : ℝ) < r := hr
    exact mul_nonneg (by positivity) (spinWeight_pos r).le

/-- **A second universal ratio at the merging point**, again the same for all hoppings. -/
theorem ratio_merging {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
    Tendsto (fun T => specificHeat t₁ t₂ (t₁ + t₂) T
        / (T * spinSusceptibility t₁ t₂ (t₁ + t₂) T)) (𝓝[>] 0)
      (𝓝 ((1 - 2 ^ (-(3 / 2) : ℝ)) * (Gamma (7 / 2) * zetaSum (5 / 2))
        / ∫ r in Ioi (0 : ℝ), r ^ (1 / 2 : ℝ) * spinWeight r)) := by
  have hJ := integral_sqrt_mul_spinWeight_pos
  have g1 : 0 < Gamma (1 / 4) := Gamma_pos_of_pos (by norm_num)
  have g2 : 0 < Gamma (3 / 4) := Gamma_pos_of_pos (by norm_num)
  have hpi := pi_pos
  have hγ : 0 < √(t₁ * t₂ * (t₁ + t₂) / 2) := by positivity
  have h := (merging_average isThermalWeight_kernel h₁ h₂).div
    (merging_average isThermalWeight_spinWeight h₁ h₂) (by positivity)
  rw [integral_sqrt_mul_kernel, mul_div_mul_left _ _ (by positivity),
    mul_div_mul_right _ _ (by positivity)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' : (0 : ℝ) < T := hT
  rw [average_ratio _ _ _ hT']
  exact div_div_div_cancel_right₀ (rpow_pos_of_pos hT' (3 / 2)).ne' _ _

/-- **Gapped phase.** At every temperature the ratio is at least `(Δ/T)²`, with
`Δ = t₃ - t₁ - t₂`, so it diverges as `T → 0`. -/
theorem ratio_gapped {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h : t₁ + t₂ < t₃)
    {T : ℝ} (hT : 0 < T) :
    ((t₃ - t₁ - t₂) / T) ^ 2
      ≤ specificHeat t₁ t₂ t₃ T / (T * spinSusceptibility t₁ t₂ t₃ T) := by
  have hc := (continuous_bandEnergy t₁ t₂ t₃).div_const T
  have iw : IntegrableOn (fun k => spinWeight (bandEnergy t₁ t₂ t₃ k / T)) cell :=
    (continuous_spinWeight.comp hc).continuousOn.integrableOn_compact isCompact_cell
  have ik : IntegrableOn (fun k => kernel (bandEnergy t₁ t₂ t₃ k / T)) cell :=
    (continuous_kernel.comp hc).continuousOn.integrableOn_compact isCompact_cell
  have hpos : 0 < ∫ k in cell, spinWeight (bandEnergy t₁ t₂ t₃ k / T) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun k => (spinWeight_pos _).le) iw]
    have : Function.support (fun k => spinWeight (bandEnergy t₁ t₂ t₃ k / T)) ∩ cell = cell :=
      inter_eq_right.2 fun k _ => (spinWeight_pos _).ne'
    rw [this]
    have h2 := volume_cell
    have hpi := pi_pos
    exact (ENNReal.toReal_pos_iff.1 (by rw [← Measure.real, h2]; positivity)).1
  rw [average_ratio _ _ _ hT, le_div_iff₀ hpos, ← integral_const_mul]
  refine setIntegral_mono_on (iw.const_mul _) ik measurableSet_cell fun k _ => ?_
  rw [kernel_eq]
  refine mul_le_mul_of_nonneg_right ?_ (spinWeight_pos _).le
  have h3 := gap_le_bandEnergy h₁.le h₂.le (by linarith : 0 ≤ t₃) k
  have h4 : 0 ≤ t₃ - t₁ - t₂ := by linarith
  gcongr

end GrapheneLowTemp
