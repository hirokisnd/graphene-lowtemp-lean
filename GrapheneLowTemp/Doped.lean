import GrapheneLowTemp.Density

/-! # Doped graphene: the specific heat is linear in temperature -/

open MeasureTheory Real Set Filter Topology

namespace GrapheneLowTemp

/-- `U - μ N` per unit cell at chemical potential `μ`: each level at `E` contributes `(E - μ)` times
its occupation. Both spins and both bands `±ε(k)` are included. -/
noncomputable def dopedEnergy (t₁ t₂ t₃ μ T : ℝ) : ℝ :=
  2 * ((2 * π) ^ 2)⁻¹ * ∫ k in cell,
    ((bandEnergy t₁ t₂ t₃ k - μ) * fermi ((bandEnergy t₁ t₂ t₃ k - μ) / T)
      + (-bandEnergy t₁ t₂ t₃ k - μ) * fermi ((-bandEnergy t₁ t₂ t₃ k - μ) / T))

/-- Specific heat per unit cell at fixed chemical potential, `T (∂S/∂T)_μ = (∂(U - μN)/∂T)_μ`. -/
noncomputable def dopedSpecificHeat (t₁ t₂ t₃ μ T : ℝ) : ℝ := deriv (dopedEnergy t₁ t₂ t₃ μ) T

lemma kernel_neg (x : ℝ) : kernel (-x) = kernel x := by
  rw [kernel_eq, kernel_eq, spinWeight_neg, neg_sq]

lemma kernel_abs (x : ℝ) : kernel |x| = kernel x := by
  rcases abs_choice x with h | h <;> rw [h]
  exact kernel_neg x

lemma kernel_le_pow_abs (x : ℝ) : kernel x ≤ 3000 * ((1 + |x|) ^ 4)⁻¹ := by
  rw [← kernel_abs]; exact kernel_le_pow (abs_nonneg x)

lemma kernel_le_const' (x : ℝ) : kernel x ≤ 3000 := by
  rw [← kernel_abs]; exact kernel_le_const (abs_nonneg x)

lemma hasDerivAt_mul_fermi (e : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun T => e * fermi (e / T)) (kernel (e / T)) T := by
  have h1 : HasDerivAt (fun T : ℝ => e / T) (-e / T ^ 2) T := by
    refine ((hasDerivAt_const T e).fun_div (hasDerivAt_id' T) hT.ne').congr_deriv ?_
    simp
  refine (((hasDerivAt_fermi _).comp T h1).const_mul e).congr_deriv ?_
  rw [kernel_eq]
  field_simp

theorem dopedSpecificHeat_eq (t₁ t₂ t₃ μ : ℝ) {T : ℝ} (hT : 0 < T) :
    dopedSpecificHeat t₁ t₂ t₃ μ T = 2 * ((2 * π) ^ 2)⁻¹ * ∫ k in cell,
      (kernel ((bandEnergy t₁ t₂ t₃ k - μ) / T) + kernel ((bandEnergy t₁ t₂ t₃ k + μ) / T)) := by
  have hc := continuous_bandEnergy t₁ t₂ t₃
  set e := bandEnergy t₁ t₂ t₃ with he
  have c1 : Continuous fun k => e k - μ := hc.sub continuous_const
  have c2 : Continuous fun k => -e k - μ := hc.neg.sub continuous_const
  have cF : ∀ T : ℝ, Continuous fun k => (e k - μ) * fermi ((e k - μ) / T)
      + (-e k - μ) * fermi ((-e k - μ) / T) := fun T =>
    (c1.mul (continuous_fermi.comp (c1.div_const T))).add
      (c2.mul (continuous_fermi.comp (c2.div_const T)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict cell)
    (F := fun T k => (e k - μ) * fermi ((e k - μ) / T) + (-e k - μ) * fermi ((-e k - μ) / T))
    (F' := fun T k => kernel ((e k - μ) / T) + kernel ((-e k - μ) / T))
    (bound := fun _ => 6000) (x₀ := T) (Ioi_mem_nhds hT)
    (Eventually.of_forall fun T => (cF T).aestronglyMeasurable)
    ((cF T).continuousOn.integrableOn_compact isCompact_cell)
    ((continuous_kernel.comp (c1.div_const T)).add
      (continuous_kernel.comp (c2.div_const T))).aestronglyMeasurable
    (Eventually.of_forall fun k T' _ => by
      have k1 := kernel_nonneg ((e k - μ) / T')
      have k2 := kernel_nonneg ((-e k - μ) / T')
      have k3 := kernel_le_const' ((e k - μ) / T')
      have k4 := kernel_le_const' ((-e k - μ) / T')
      rw [Real.norm_of_nonneg (by linarith)]
      linarith)
    (continuousOn_const.integrableOn_compact isCompact_cell)
    (Eventually.of_forall fun k T' hT' =>
      (hasDerivAt_mul_fermi _ hT').add (hasDerivAt_mul_fermi _ hT'))
  have h' : HasDerivAt (dopedEnergy t₁ t₂ t₃ μ) _ T := h.2.const_mul (2 * ((2 * π) ^ 2)⁻¹)
  rw [dopedSpecificHeat, h'.deriv]
  have e2 : ∀ k, kernel ((-e k - μ) / T) = kernel ((e k + μ) / T) := fun k => by
    rw [← kernel_neg]; congr 1; ring
  simp only [e2]

/-- At zero chemical potential this is the specific heat studied in the other files. -/
theorem dopedSpecificHeat_zero (t₁ t₂ t₃ : ℝ) {T : ℝ} (hT : 0 < T) :
    dopedSpecificHeat t₁ t₂ t₃ 0 T = specificHeat t₁ t₂ t₃ T := by
  rw [dopedSpecificHeat_eq _ _ _ _ hT, specificHeat_eq _ _ _ hT]
  simp only [sub_zero, add_zero, ← two_mul]
  rw [integral_const_mul]
  have := pi_pos
  field_simp

/-- Electron doping and hole doping are equivalent. -/
theorem dopedSpecificHeat_neg (t₁ t₂ t₃ μ : ℝ) {T : ℝ} (hT : 0 < T) :
    dopedSpecificHeat t₁ t₂ t₃ (-μ) T = dopedSpecificHeat t₁ t₂ t₃ μ T := by
  rw [dopedSpecificHeat_eq _ _ _ _ hT, dopedSpecificHeat_eq _ _ _ _ hT]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  simp only [add_comm]

/-! ### Integrals over the energy -/

lemma integral_kernel_Ioi : ∫ x in Ioi (0 : ℝ), kernel x = π ^ 2 / 6 := by
  have h := fermi_moment (s := 2) (by norm_num)
  have g : Gamma ((2 : ℝ) + 1) = 2 := by
    have := Gamma_nat_eq_factorial 2
    norm_num [Nat.factorial] at this ⊢
  have z : zetaSum 2 = π ^ 2 / 6 := by
    have h1 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton] at h1
    rw [zetaSum]
    simp only [rpow_two]
    have h2 := h1.tsum_eq
    push_cast at h2
    rw [h2]; norm_num
  have p : (2 : ℝ) ^ ((1 : ℝ) - 2) = 1 / 2 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, rpow_neg_one]; norm_num
  rw [g, z, p] at h
  rw [show π ^ 2 / 6 = (1 - 1 / 2) * (2 * (π ^ 2 / 6)) by ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [kernel, rpow_two]

/-- The Sommerfeld integral. -/
lemma integral_kernel_real : ∫ x : ℝ, kernel x = π ^ 2 / 3 := by
  have h := integral_comp_abs (f := kernel)
  simp only [kernel_abs] at h
  rw [h, integral_kernel_Ioi]; ring

lemma integrable_kernel : Integrable kernel := by
  by_contra h
  have h1 := integral_kernel_real
  rw [integral_undef h] at h1
  have := pi_pos
  have : 0 < π ^ 2 / 3 := by positivity
  linarith

/-! ### The density of states -/

/-- The triangle area at energy `r` and angle `θ`. -/
noncomputable def areaPolar (t₁ t₂ t₃ r θ : ℝ) : ℝ :=
  triangleArea t₁ t₂ √((r * cos θ - t₃) ^ 2 + (r * sin θ) ^ 2)

/-- `ρ(μ) = ∫ dθ / A(μ, θ)`, where `A(μ, θ)` is the area of the triangle with sides `t₁`, `t₂` and
`|t₃ - μ e^{iθ}|`. The electronic density of states per unit cell and energy, with both spins, is
`μ ρ(μ) / (2 π²)`. -/
noncomputable def angularDensity (t₁ t₂ t₃ μ : ℝ) : ℝ :=
  ∫ θ in Ioo (-π) π, (areaPolar t₁ t₂ t₃ μ θ)⁻¹

lemma continuous_areaPolar (t₁ t₂ t₃ : ℝ) :
    Continuous fun p : ℝ × ℝ => areaPolar t₁ t₂ t₃ p.1 p.2 := by
  unfold areaPolar triangleArea; fun_prop

lemma continuous_areaPolar_left (t₁ t₂ t₃ θ : ℝ) :
    Continuous fun r : ℝ => areaPolar t₁ t₂ t₃ r θ := by
  unfold areaPolar triangleArea; fun_prop

lemma continuous_areaPolar_right (t₁ t₂ t₃ r : ℝ) :
    Continuous fun θ : ℝ => areaPolar t₁ t₂ t₃ r θ := by
  unfold areaPolar triangleArea; fun_prop

lemma areaPolar_eq (t₁ t₂ t₃ r θ : ℝ) :
    areaPolar t₁ t₂ t₃ r θ = areaAt t₁ t₂ t₃ (r * cos θ, r * sin θ) := rfl

lemma areaPolar_zero (t₁ t₂ : ℝ) {t₃ : ℝ} (h₃ : 0 < t₃) (θ : ℝ) :
    areaPolar t₁ t₂ t₃ 0 θ = triangleArea t₁ t₂ t₃ := by
  simp [areaPolar, sqrt_sq h₃.le]

attribute [local irreducible] areaPolar areaAt triangleArea

/-- Below the van Hove energies the disc of radius `E` lies inside the set of values. -/
lemma disc_subset {t₁ t₂ t₃ E : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (hE1 : E < t₁ + t₂ - t₃) (hE2 : E < t₃ - |t₁ - t₂|) {w : ℝ × ℝ}
    (hw : √(w.1 ^ 2 + w.2 ^ 2) ≤ E) : w ∈ valueSet t₁ t₂ t₃ := by
  have hE0 : 0 ≤ E := (sqrt_nonneg _).trans hw
  have hsq : w.1 ^ 2 + w.2 ^ 2 ≤ E ^ 2 := by
    rw [← sq_sqrt (by positivity : 0 ≤ w.1 ^ 2 + w.2 ^ 2)]; gcongr
  have hx := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg w.2] : w.1 ^ 2 ≤ E ^ 2) hE0
  have ha := abs_nonneg (t₁ - t₂)
  constructor
  · rw [← sq_abs (t₁ - t₂)]
    nlinarith [sq_nonneg w.2]
  · nlinarith

lemma triangleArea_pos_of_mem {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) {w : ℝ × ℝ}
    (hw : w ∈ valueSet t₁ t₂ t₃) : 0 < areaAt t₁ t₂ t₃ w := by
  rw [← shearMap_image h₁ h₂ t₃] at hw
  obtain ⟨q, hq, rfl⟩ := hw
  have hs : 0 < sin q.1 := sin_pos_of_pos_of_lt_pi hq.1.1 hq.1.2
  rw [areaAt_shear h₁ h₂ t₃ hs.le]; positivity

lemma areaPolar_pos {t₁ t₂ t₃ E r : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (hE1 : E < t₁ + t₂ - t₃) (hE2 : E < t₃ - |t₁ - t₂|) (hr : 0 ≤ r) (hrE : r ≤ E) (θ : ℝ) :
    0 < areaPolar t₁ t₂ t₃ r θ := by
  have hw : √((r * cos θ) ^ 2 + (r * sin θ) ^ 2) ≤ E := by
    rw [show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 by
      nlinarith [sin_sq_add_cos_sq θ], sqrt_sq hr]
    exact hrE
  rw [areaPolar_eq]
  exact triangleArea_pos_of_mem h₁ h₂ (disc_subset (w := (r * cos θ, r * sin θ)) h₁ h₂ h₃ hE1 hE2 hw)

/-- A positive lower bound for the area, uniform up to energy `E`. -/
lemma areaPolar_lower {t₁ t₂ t₃ E : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (hE1 : E < t₁ + t₂ - t₃) (hE2 : E < t₃ - |t₁ - t₂|) (hE : 0 ≤ E) :
    ∃ a > 0, ∀ r ∈ Icc 0 E, ∀ θ ∈ Icc (-π) π, a ≤ areaPolar t₁ t₂ t₃ r θ := by
  have hpi := pi_pos
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 E ×ˢ Icc (-π) π)).exists_isMinOn
    ⟨(0, 0), ⟨le_rfl, hE⟩, by constructor <;> linarith⟩
    (continuous_areaPolar t₁ t₂ t₃).continuousOn
  exact ⟨areaPolar t₁ t₂ t₃ p.1 p.2, areaPolar_pos h₁ h₂ h₃ hE1 hE2 hp.1.1 hp.1.2 p.2,
    fun r hr θ hθ => isMinOn_iff.1 hmin (r, θ) ⟨hr, hθ⟩⟩

/-- Near zero energy the density is that of two Dirac cones. -/
theorem angularDensity_tendsto_zero {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (h₁₂ : t₃ < t₁ + t₂) (h₂₃ : t₁ < t₂ + t₃) (h₁₃ : t₂ < t₁ + t₃) :
    Tendsto (angularDensity t₁ t₂ t₃) (𝓝[>] 0) (𝓝 (2 * π / triangleArea t₁ t₂ t₃)) := by
  have hpi := pi_pos
  have hab : |t₁ - t₂| < t₃ := abs_lt.2 ⟨by linarith, by linarith⟩
  set E := min (t₁ + t₂ - t₃) (t₃ - |t₁ - t₂|) / 2 with hE
  have hm : 0 < min (t₁ + t₂ - t₃) (t₃ - |t₁ - t₂|) := lt_min (by linarith) (by linarith)
  have hE0 : 0 < E := by positivity
  have hE1 : E < t₁ + t₂ - t₃ := (half_lt_self hm).trans_le (min_le_left _ _)
  have hE2 : E < t₃ - |t₁ - t₂| := (half_lt_self hm).trans_le (min_le_right _ _)
  obtain ⟨a, ha, hlow⟩ := areaPolar_lower h₁ h₂ h₃ hE1 hE2 hE0.le
  have e0 : ∀ θ, areaPolar t₁ t₂ t₃ 0 θ = triangleArea t₁ t₂ t₃ := areaPolar_zero t₁ t₂ h₃
  have hS : 0 < triangleArea t₁ t₂ t₃ := by
    rw [← e0 0]; exact areaPolar_pos h₁ h₂ h₃ hE1 hE2 le_rfl hE0.le 0
  have hval : 2 * π / triangleArea t₁ t₂ t₃
      = ∫ θ in Ioo (-π) π, (areaPolar t₁ t₂ t₃ 0 θ)⁻¹ := by
    simp only [e0]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring
  rw [hval]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => a⁻¹) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun r => Measurable.aestronglyMeasurable ?_
    exact (continuous_areaPolar_right t₁ t₂ t₃ r).measurable.inv
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hE0)] with r hr1 hr2
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun θ hθ => ?_)
    have hl := hlow r ⟨le_of_lt hr1, le_of_lt hr2⟩ θ (Ioo_subset_Icc_self hθ)
    rw [Real.norm_of_nonneg (inv_nonneg.2 (ha.le.trans hl))]
    gcongr
  · exact integrableOn_const (by simp)
  · refine Eventually.of_forall fun θ => ?_
    have hc : Continuous fun r => areaPolar t₁ t₂ t₃ r θ :=
      continuous_areaPolar_left t₁ t₂ t₃ θ
    exact ((hc.tendsto 0).inv₀ (by rw [e0]; exact hS.ne')).mono_left nhdsWithin_le_nhds

/-! ### The low-temperature limit -/

/-- The part of the integral with energies in `(0, E)`. -/
lemma disc_limit {t₁ t₂ t₃ E μ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (hE1 : E < t₁ + t₂ - t₃) (hE2 : E < t₃ - |t₁ - t₂|) (hμ : 0 < μ) (hμE : μ < E) :
    Tendsto (fun T : ℝ => (∫ w in {w : ℝ × ℝ | √(w.1 ^ 2 + w.2 ^ 2) < E},
        kernel ((√(w.1 ^ 2 + w.2 ^ 2) - μ) / T) / areaAt t₁ t₂ t₃ w) / T) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 3 * (μ * angularDensity t₁ t₂ t₃ μ))) := by
  have hpi := pi_pos
  obtain ⟨a, ha, hlow⟩ := areaPolar_lower h₁ h₂ h₃ hE1 hE2 (hμ.trans hμE).le
  set B : Set (ℝ × ℝ) := {w | √(w.1 ^ 2 + w.2 ^ 2) < E} with hB
  have hBm : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  set D : Set (ℝ × ℝ) := Ioo 0 E ×ˢ Ioo (-π) π with hD
  have hDm : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
  have hAm : Measurable fun p : ℝ × ℝ => (areaPolar t₁ t₂ t₃ p.1 p.2)⁻¹ :=
    (continuous_areaPolar t₁ t₂ t₃).measurable.inv
  set G : ℝ → ℝ × ℝ → ℝ := fun T => D.indicator fun p =>
    p.1 * (kernel ((p.1 - μ) / T) * (areaPolar t₁ t₂ t₃ p.1 p.2)⁻¹) with hG
  have hGm : ∀ T, Measurable (G T) := fun T => by
    refine Measurable.indicator ?_ hDm
    exact measurable_fst.mul
      ((continuous_kernel.comp ((continuous_fst.sub continuous_const).div_const T)).measurable.mul hAm)
  have hpol : ∀ T, ∫ w in B, kernel ((√(w.1 ^ 2 + w.2 ^ 2) - μ) / T) / areaAt t₁ t₂ t₃ w
      = ∫ p, G T p := by
    intro T
    rw [← integral_indicator hBm, ← integral_comp_polarCoord_symm, polarCoord_target,
      ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π
    · have hr : 0 < p.1 := hp.1
      have e1 : √((p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2) = p.1 := by
        rw [show (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 by
          nlinarith [sin_sq_add_cos_sq p.2], sqrt_sq hr.le]
      simp only [hG]
      rw [indicator_of_mem hp, polarCoord_symm_apply]
      by_cases hpE : p.1 < E
      · rw [indicator_of_mem (show (p.1 * cos p.2, p.1 * sin p.2) ∈ B by
            rw [hB, mem_ofPred_eq, e1]; exact hpE),
          indicator_of_mem (show p ∈ D from ⟨⟨hr, hpE⟩, hp.2⟩)]
        simp only [e1, smul_eq_mul, div_eq_mul_inv]
        rw [areaPolar_eq]
      · rw [indicator_of_notMem (show (p.1 * cos p.2, p.1 * sin p.2) ∉ B by
            rw [hB, mem_ofPred_eq, e1]; exact hpE),
          indicator_of_notMem (show p ∉ D from fun h => hpE h.1.2), smul_zero]
    · simp only [hG]
      rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ D from fun h => hp ⟨h.1.1, h.2⟩)]
  have hscale : ∀ T : ℝ, 0 < T → (∫ p, G T p) / T = ∫ q : ℝ × ℝ, G T (μ + T * q.1, q.2) := by
    intro T hT
    have h := integral_comp_matrix (φ := fun p => G T ((μ, 0) + p))
      ((hGm T).comp (by fun_prop)) (a := T) (b := 0) (c := 0) (d := 1) (by simpa using hT.ne')
    rw [integral_add_left_eq_self (fun p => G T p) (μ, 0),
      show T * 1 - 0 * 0 = T by ring, abs_of_pos hT] at h
    rw [div_eq_inv_mul, ← h]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp
  refine Tendsto.congr' (f₁ := fun T : ℝ => ∫ q : ℝ × ℝ, G T (μ + T * q.1, q.2)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT
    rw [hpol, hscale T hT]
  have hlim : π ^ 2 / 3 * (μ * angularDensity t₁ t₂ t₃ μ) = ∫ q : ℝ × ℝ, kernel q.1
      * (Ioo (-π) π).indicator (fun θ => μ * (areaPolar t₁ t₂ t₃ μ θ)⁻¹) q.2 := by
    rw [Measure.volume_eq_prod, integral_prod_mul, integral_kernel_real,
      integral_indicator measurableSet_Ioo, integral_const_mul]; rfl
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun q : ℝ × ℝ => kernel q.1
      * (Ioo (-π) π).indicator (fun _ => E * a⁻¹) q.2) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun T => ((hGm T).comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have hT' : (0 : ℝ) < T := hT
    refine Eventually.of_forall fun q => ?_
    have hE0 : 0 < E := hμ.trans hμE
    by_cases hq : (μ + T * q.1, q.2) ∈ D
    · simp only [hG]
      rw [indicator_of_mem hq, indicator_of_mem hq.2]
      have hl := hlow _ (Ioo_subset_Icc_self hq.1) _ (Ioo_subset_Icc_self hq.2)
      have e1 : (μ + T * q.1 - μ) / T = q.1 := by field_simp; ring
      have hk := kernel_nonneg q.1
      have hr0 : 0 < μ + T * q.1 := hq.1.1
      have hr1 : μ + T * q.1 < E := hq.1.2
      have hap : 0 < areaPolar t₁ t₂ t₃ (μ + T * q.1) q.2 := ha.trans_le hl
      simp only [e1]
      rw [Real.norm_of_nonneg (by positivity)]
      have hi : (areaPolar t₁ t₂ t₃ (μ + T * q.1) q.2)⁻¹ ≤ a⁻¹ := by gcongr
      calc (μ + T * q.1) * (kernel q.1 * (areaPolar t₁ t₂ t₃ (μ + T * q.1) q.2)⁻¹)
          ≤ E * (kernel q.1 * a⁻¹) := by gcongr
        _ = kernel q.1 * (E * a⁻¹) := by ring
    · simp only [hG]
      rw [indicator_of_notMem hq, norm_zero]
      exact mul_nonneg (kernel_nonneg _) (indicator_nonneg (fun _ _ => by positivity) _)
  · exact integrable_kernel.mul_prod
      ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo)
  · refine Eventually.of_forall fun q => ?_
    by_cases hθ : q.2 ∈ Ioo (-π) π
    · rw [indicator_of_mem hθ]
      have hline : Continuous fun T : ℝ => μ + T * q.1 := by fun_prop
      have ht : Tendsto (fun T : ℝ => μ + T * q.1) (𝓝[>] 0) (𝓝 μ) := by
        have := (hline.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      have hcA : Continuous fun r => areaPolar t₁ t₂ t₃ r q.2 :=
        continuous_areaPolar_left t₁ t₂ t₃ q.2
      have hap := areaPolar_pos h₁ h₂ h₃ hE1 hE2 hμ.le hμE.le q.2
      have h1 := (ht.mul (((hcA.tendsto μ).inv₀ hap.ne').comp ht)).const_mul (kernel q.1)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin, ht.eventually (Ioo_mem_nhds hμ hμE)] with T hT hr
      have hT' : (0 : ℝ) < T := hT
      have e1 : (μ + T * q.1 - μ) / T = q.1 := by field_simp; ring
      simp only [hG]
      rw [indicator_of_mem (show (μ + T * q.1, q.2) ∈ D from ⟨hr, hθ⟩)]
      simp only [e1, Function.comp]
      ring
    · rw [indicator_of_notMem hθ, mul_zero]
      refine tendsto_const_nhds.congr fun T => ?_
      simp only [hG]
      rw [indicator_of_notMem (fun h : (μ + T * q.1, q.2) ∈ D => hθ h.2)]

/-- Levels at a distance at least `δ` from the chemical potential do not contribute. -/
lemma kernel_far {δ T x : ℝ} (hδ : 0 < δ) (hT : 0 < T) (hx : δ ≤ |x|) :
    kernel (x / T) ≤ 3000 / δ ^ 4 * T ^ 4 := by
  refine (kernel_le_pow_abs _).trans ?_
  have h1 : δ / T ≤ 1 + |x / T| := by
    rw [abs_div, abs_of_pos hT]
    have : δ / T ≤ |x| / T := by gcongr
    linarith
  have h2 : ((1 + |x / T|) ^ 4)⁻¹ ≤ ((δ / T) ^ 4)⁻¹ := by gcongr
  calc 3000 * ((1 + |x / T|) ^ 4)⁻¹ ≤ 3000 * ((δ / T) ^ 4)⁻¹ := by gcongr
    _ = 3000 / δ ^ 4 * T ^ 4 := by field_simp

lemma tendsto_cube (c : ℝ) : Tendsto (fun T : ℝ => c * T ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous fun T : ℝ => c * T ^ 3 := by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- **Doped graphene.** Take hoppings in the semimetal phase and a chemical potential `μ > 0` below
both `t₁ + t₂ - t₃` and `t₃ - |t₁ - t₂|`. Then the specific heat is linear in `T`:
`C(T) / T → (μ / 6) ∫ dθ / A(μ, θ)`, where `A(μ, θ)` is the area of the triangle with sides `t₁`,
`t₂` and `|t₃ - μ e^{iθ}|`. The formula is exact in `μ`; it is not an expansion in small doping.
For `μ < 0` use `dopedSpecificHeat_neg`. -/
theorem dopedSpecificHeat_linear {t₁ t₂ t₃ μ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (hμ : 0 < μ) (hμ1 : μ < t₁ + t₂ - t₃) (hμ2 : μ < t₃ - |t₁ - t₂|) :
    Tendsto (fun T => dopedSpecificHeat t₁ t₂ t₃ μ T / T) (𝓝[>] 0)
      (𝓝 (μ / 6 * angularDensity t₁ t₂ t₃ μ)) := by
  have hpi := pi_pos
  obtain ⟨E, hμE, hE⟩ := exists_between (lt_min hμ1 hμ2)
  have hE1 : E < t₁ + t₂ - t₃ := hE.trans_le (min_le_left _ _)
  have hE2 : E < t₃ - |t₁ - t₂| := hE.trans_le (min_le_right _ _)
  set B : Set (ℝ × ℝ) := {w | √(w.1 ^ 2 + w.2 ^ 2) < E} with hB
  set V := valueSet t₁ t₂ t₃ with hV
  have hBm : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hVm : MeasurableSet V := measurableSet_valueSet _ _ _
  have hBV : B ⊆ V := fun w hw => disc_subset h₁ h₂ h₃ hE1 hE2 (le_of_lt hw)
  have hone := (integral_cell_eq_valueSet (h := fun _ => 1) continuous_const h₁ h₂ t₃).1
  set c1 := ∫ w in V \ B, 1 / areaAt t₁ t₂ t₃ w with hc1
  -- upper band, away from the Fermi level
  have hfar : Tendsto (fun T : ℝ => (∫ w in V \ B,
      kernel ((√(w.1 ^ 2 + w.2 ^ 2) - μ) / T) / areaAt t₁ t₂ t₃ w) / T) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_cube (3000 / (E - μ) ^ 4 * c1))
    · filter_upwards [self_mem_nhdsWithin] with T hT
      refine div_nonneg (setIntegral_nonneg (hVm.diff hBm) fun w hw => ?_) (le_of_lt hT)
      exact div_nonneg (kernel_nonneg _) (triangleArea_pos_of_mem h₁ h₂ hw.1).le
    · filter_upwards [self_mem_nhdsWithin] with T hT
      have hT' : (0 : ℝ) < T := hT
      have hint := (integral_cell_eq_valueSet (h := fun e => kernel ((e - μ) / T))
        (continuous_kernel.comp (by fun_prop)) h₁ h₂ t₃).1
      have h1 : ∫ w in V \ B, kernel ((√(w.1 ^ 2 + w.2 ^ 2) - μ) / T) / areaAt t₁ t₂ t₃ w
          ≤ ∫ w in V \ B, 3000 / (E - μ) ^ 4 * T ^ 4 * (1 / areaAt t₁ t₂ t₃ w) := by
        refine setIntegral_mono_on (hint.mono_set sdiff_subset)
          ((hone.mono_set sdiff_subset).const_mul _) (hVm.diff hBm) fun w hw => ?_
        have hA := triangleArea_pos_of_mem h₁ h₂ hw.1
        have hw2 : E ≤ √(w.1 ^ 2 + w.2 ^ 2) := not_lt.1 hw.2
        have hk := kernel_far (δ := E - μ) (x := √(w.1 ^ 2 + w.2 ^ 2) - μ) (by linarith) hT'
          (by rw [abs_of_nonneg (by linarith)]; linarith)
        rw [mul_one_div]
        gcongr
      rw [integral_const_mul] at h1
      rw [div_le_iff₀ hT']
      refine h1.trans (le_of_eq ?_)
      ring
  -- lower band
  have hlowband : Tendsto (fun T : ℝ => (∫ k in cell,
      kernel ((bandEnergy t₁ t₂ t₃ k + μ) / T)) / T) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_cube (3000 / μ ^ 4 * (2 * π) ^ 2))
    · filter_upwards [self_mem_nhdsWithin] with T hT
      exact div_nonneg (setIntegral_nonneg measurableSet_cell fun _ _ => kernel_nonneg _)
        (le_of_lt hT)
    · filter_upwards [self_mem_nhdsWithin] with T hT
      have hT' : (0 : ℝ) < T := hT
      have hb : ∀ k ∈ cell, ‖kernel ((bandEnergy t₁ t₂ t₃ k + μ) / T)‖ ≤ 3000 / μ ^ 4 * T ^ 4 :=
        fun k _ => by
          have h0 := bandEnergy_nonneg t₁ t₂ t₃ k
          rw [Real.norm_of_nonneg (kernel_nonneg _)]
          exact kernel_far hμ hT' (by rw [abs_of_nonneg (by linarith)]; linarith)
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure (ℝ × ℝ)))
        isCompact_cell.measure_lt_top hb
      rw [volume_cell] at h1
      rw [div_le_iff₀ hT']
      refine ((le_abs_self _).trans h1).trans (le_of_eq ?_)
      ring
  have h := (((disc_limit h₁ h₂ h₃ hE1 hE2 hμ hμE).add hfar).add hlowband).const_mul
    (2 * ((2 * π) ^ 2)⁻¹)
  have hval : 2 * ((2 * π) ^ 2)⁻¹ * (π ^ 2 / 3 * (μ * angularDensity t₁ t₂ t₃ μ) + 0 + 0)
      = μ / 6 * angularDensity t₁ t₂ t₃ μ := by
    field_simp; ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' : (0 : ℝ) < T := hT
  have hc := continuous_bandEnergy t₁ t₂ t₃
  have hint := integral_cell_eq_valueSet (h := fun e => kernel ((e - μ) / T))
    (continuous_kernel.comp (by fun_prop)) h₁ h₂ t₃
  have hsplit : ∫ w in V, kernel ((√(w.1 ^ 2 + w.2 ^ 2) - μ) / T) / areaAt t₁ t₂ t₃ w
      = (∫ w in B, kernel ((√(w.1 ^ 2 + w.2 ^ 2) - μ) / T) / areaAt t₁ t₂ t₃ w)
        + ∫ w in V \ B, kernel ((√(w.1 ^ 2 + w.2 ^ 2) - μ) / T) / areaAt t₁ t₂ t₃ w := by
    rw [← setIntegral_union disjoint_sdiff_right (hVm.diff hBm) (hint.1.mono_set hBV)
      (hint.1.mono_set sdiff_subset), union_sdiff_cancel hBV]
  have i1 : IntegrableOn (fun k => kernel ((bandEnergy t₁ t₂ t₃ k - μ) / T)) cell :=
    (continuous_kernel.comp ((hc.sub continuous_const).div_const T)).continuousOn.integrableOn_compact
      isCompact_cell
  have i2 : IntegrableOn (fun k => kernel ((bandEnergy t₁ t₂ t₃ k + μ) / T)) cell :=
    (continuous_kernel.comp ((hc.add continuous_const).div_const T)).continuousOn.integrableOn_compact
      isCompact_cell
  rw [dopedSpecificHeat_eq _ _ _ _ hT', integral_add i1 i2, hint.2, hsplit]
  ring

/-- **Weak doping.** The coefficient of the linear law behaves as `π μ / (3 S)` when `μ → 0`, with
`S` the area of the triangle whose sides are the hoppings. -/
theorem doping_coefficient_small {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (h₁₂ : t₃ < t₁ + t₂) (h₂₃ : t₁ < t₂ + t₃) (h₁₃ : t₂ < t₁ + t₃) :
    Tendsto (fun μ => μ / 6 * angularDensity t₁ t₂ t₃ μ / μ) (𝓝[>] 0)
      (𝓝 (π / (3 * triangleArea t₁ t₂ t₃))) := by
  have h := (angularDensity_tendsto_zero h₁ h₂ h₃ h₁₂ h₂₃ h₁₃).const_mul (1 / 6)
  have e : 1 / 6 * (2 * π / triangleArea t₁ t₂ t₃) = π / (3 * triangleArea t₁ t₂ t₃) := by
    rw [← div_div]; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have hμ' : (0 : ℝ) < μ := hμ
  field_simp

end GrapheneLowTemp
