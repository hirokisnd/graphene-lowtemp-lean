import GrapheneLowTemp.Susceptibility

/-!
# An exact change of variables for the honeycomb lattice

The off-diagonal Bloch element `w = blochSum t₁ t₂ t₃ k` itself is used as the integration variable.
Its density is `1 / A(w)`, where `A(w)` is the area of the triangle with sides `t₁`, `t₂` and
`|w - t₃|`. No expansion around the Dirac points is made.
-/

open MeasureTheory Real Set Filter Topology

namespace GrapheneLowTemp

/-- Area of the triangle with sides `t₁`, `t₂` and the distance from `w` to `(t₃, 0)`. -/
noncomputable def areaAt (t₁ t₂ t₃ : ℝ) (w : ℝ × ℝ) : ℝ :=
  triangleArea t₁ t₂ √((w.1 - t₃) ^ 2 + w.2 ^ 2)

/-- The values taken by the Bloch element, without the boundary. -/
def valueSet (t₁ t₂ t₃ : ℝ) : Set (ℝ × ℝ) :=
  {w | (t₁ - t₂) ^ 2 < (w.1 - t₃) ^ 2 + w.2 ^ 2 ∧ (w.1 - t₃) ^ 2 + w.2 ^ 2 < (t₁ + t₂) ^ 2}

/-- The Bloch element as a map of the plane, in the sheared momenta `(k₁ - k₂, k₂)`. -/
noncomputable def shearMap (t₁ t₂ t₃ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (t₁ * cos (q.1 + q.2) + t₂ * cos q.2 + t₃, t₁ * sin (q.1 + q.2) + t₂ * sin q.2)

noncomputable def shearDeriv (t₁ t₂ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-(t₁ * sin (q.1 + q.2)), -(t₁ * sin (q.1 + q.2)) - t₂ * sin q.2;
       t₁ * cos (q.1 + q.2), t₁ * cos (q.1 + q.2) + t₂ * cos q.2]).toContinuousLinearMap

lemma det_shearDeriv (t₁ t₂ : ℝ) (q : ℝ × ℝ) : (shearDeriv t₁ t₂ q).det = -(t₁ * t₂ * sin q.1) := by
  have h : sin q.1 = sin (q.1 + q.2) * cos q.2 - cos (q.1 + q.2) * sin q.2 := by
    rw [← sin_sub]; congr 1; ring
  rw [h]
  simp only [shearDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  ring

lemma hasFDerivAt_shearMap (t₁ t₂ t₃ : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (shearMap t₁ t₂ t₃) (shearDeriv t₁ t₂ q) q := by
  have hs : HasFDerivAt (fun q : ℝ × ℝ => q.1 + q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have a := ((hs.cos.const_mul t₁).add (h2.cos.const_mul t₂)).add_const t₃
  have b := (hs.sin.const_mul t₁).add (h2.sin.const_mul t₂)
  refine (a.prodMk b).congr_fderiv ?_
  unfold shearDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp; ring

lemma shear_dist (t₁ t₂ t₃ : ℝ) (q : ℝ × ℝ) :
    ((shearMap t₁ t₂ t₃ q).1 - t₃) ^ 2 + (shearMap t₁ t₂ t₃ q).2 ^ 2
      = t₁ ^ 2 + t₂ ^ 2 + 2 * t₁ * t₂ * cos q.1 := by
  have h : cos q.1 = cos (q.1 + q.2) * cos q.2 + sin (q.1 + q.2) * sin q.2 := by
    rw [← cos_sub]; congr 1; ring
  rw [h]
  simp only [shearMap]
  linear_combination t₁ ^ 2 * sin_sq_add_cos_sq (q.1 + q.2) + t₂ ^ 2 * sin_sq_add_cos_sq q.2

lemma areaAt_shear {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (t₃ : ℝ) {q : ℝ × ℝ}
    (hq : 0 ≤ sin q.1) : areaAt t₁ t₂ t₃ (shearMap t₁ t₂ t₃ q) = t₁ * t₂ * sin q.1 / 2 := by
  rw [areaAt, shear_dist, triangleArea]
  have h0 : 0 ≤ t₁ ^ 2 + t₂ ^ 2 + 2 * t₁ * t₂ * cos q.1 := by
    rw [← shear_dist t₁ t₂ t₃]; positivity
  have hs := sq_sqrt h0
  set ρ := √(t₁ ^ 2 + t₂ ^ 2 + 2 * t₁ * t₂ * cos q.1)
  have e : (t₁ + t₂ + ρ) * (-t₁ + t₂ + ρ) * (t₁ - t₂ + ρ) * (t₁ + t₂ - ρ)
      = (2 * (t₁ * t₂ * sin q.1)) ^ 2 := by
    linear_combination (-(ρ ^ 2) + t₁ ^ 2 + t₂ ^ 2 - 2 * t₁ * t₂ * cos q.1) * hs
      + (-4 * t₁ ^ 2 * t₂ ^ 2) * sin_sq_add_cos_sq q.1
  rw [e, sqrt_sq (by positivity)]
  ring

/-- The half of the sheared cell on which the Bloch element is injective. -/
noncomputable def shearCell : Set (ℝ × ℝ) := Ioo 0 π ×ˢ Ioc (-π) π

lemma measurableSet_shearCell : MeasurableSet shearCell := measurableSet_Ioo.prod measurableSet_Ioc

lemma shearMap_injOn {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (t₃ : ℝ) :
    InjOn (shearMap t₁ t₂ t₃) shearCell := by
  intro q hq p hp h
  have hd := shear_dist t₁ t₂ t₃ q
  rw [h, shear_dist] at hd
  have hc : cos q.1 = cos p.1 := by
    have h12 : (2 * t₁ * t₂) ≠ 0 := by positivity
    exact mul_left_cancel₀ h12 (by linarith)
  have h1 : q.1 = p.1 := injOn_cos (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hp.1) hc
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [shearMap, h1, cos_add, sin_add] at e1 e2
  set a := t₁ * cos p.1 + t₂ with ha
  set b := t₁ * sin p.1 with hb
  have hb0 : 0 < b := mul_pos h₁ (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2)
  have f1 : a * (cos q.2 - cos p.2) - b * (sin q.2 - sin p.2) = 0 := by
    rw [ha, hb]; linear_combination e1
  have f2 : b * (cos q.2 - cos p.2) + a * (sin q.2 - sin p.2) = 0 := by
    rw [ha, hb]; linear_combination e2
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  have g1 : cos q.2 = cos p.2 := by
    have : (a ^ 2 + b ^ 2) * (cos q.2 - cos p.2) = 0 := by linear_combination a * f1 + b * f2
    linarith [(mul_eq_zero.1 this).resolve_left hab]
  have g2 : sin q.2 = sin p.2 := by
    have : (a ^ 2 + b ^ 2) * (sin q.2 - sin p.2) = 0 := by linear_combination a * f2 - b * f1
    linarith [(mul_eq_zero.1 this).resolve_left hab]
  have h2 : q.2 = p.2 := by
    have k1 := Complex.arg_cos_add_sin_mul_I hq.2
    have k2 := Complex.arg_cos_add_sin_mul_I hp.2
    rw [← k1, ← k2, ← Complex.ofReal_cos, ← Complex.ofReal_sin, g1, g2]
    simp
  exact Prod.ext h1 h2

lemma shearMap_image {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (t₃ : ℝ) :
    shearMap t₁ t₂ t₃ '' shearCell = valueSet t₁ t₂ t₃ := by
  have h12 : 0 < 2 * t₁ * t₂ := by positivity
  apply Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    rw [valueSet, mem_ofPred_eq, shear_dist]
    have c1 : cos q.1 < 1 := by
      have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ (Ioo_subset_Icc_self hq.1) hq.1.1
      simpa using this
    have c2 : -1 < cos q.1 := by
      have := strictAntiOn_cos (Ioo_subset_Icc_self hq.1) ⟨pi_pos.le, le_rfl⟩ hq.1.2
      simpa using this
    constructor <;> nlinarith
  · intro w hw
    obtain ⟨hw1, hw2⟩ := hw
    set c := ((w.1 - t₃) ^ 2 + w.2 ^ 2 - t₁ ^ 2 - t₂ ^ 2) / (2 * t₁ * t₂) with hc
    have hcm : c * (2 * t₁ * t₂) = (w.1 - t₃) ^ 2 + w.2 ^ 2 - t₁ ^ 2 - t₂ ^ 2 := by
      rw [hc]; field_simp
    have c1 : -1 < c := by rw [hc, lt_div_iff₀ h12]; nlinarith
    have c2 : c < 1 := by rw [hc, div_lt_iff₀ h12]; nlinarith
    have hcos : cos (arccos c) = c := cos_arccos c1.le c2.le
    have hA0 : 0 < arccos c := arccos_pos.2 c2
    have hApi : arccos c < π := by
      refine lt_of_le_of_ne (arccos_le_pi c) fun h => ?_
      rw [h, cos_pi] at hcos; linarith
    set a := t₁ * c + t₂ with ha
    set b := t₁ * sin (arccos c) with hb
    have hb0 : 0 < b := mul_pos h₁ (sin_pos_of_pos_of_lt_pi hA0 hApi)
    have hsq := sin_sq_add_cos_sq (arccos c)
    rw [hcos] at hsq
    have hR : a ^ 2 + b ^ 2 = (w.1 - t₃) ^ 2 + w.2 ^ 2 := by
      rw [ha, hb]; linear_combination t₁ ^ 2 * hsq + hcm
    have hR0 : 0 < a ^ 2 + b ^ 2 := by positivity
    set x := (a * (w.1 - t₃) + b * w.2) / (a ^ 2 + b ^ 2) with hx
    set y := (a * w.2 - b * (w.1 - t₃)) / (a ^ 2 + b ^ 2) with hy
    set z : ℂ := ⟨x, y⟩ with hz
    have hzn : ‖z‖ = 1 := by
      have : Complex.normSq z = 1 := by
        rw [hz, Complex.normSq_mk, hx, hy]
        field_simp
        rw [hR]; ring_nf
        have hh : a ^ 2 + b ^ 2 = w.1 ^ 2 - 2 * w.1 * t₃ + t₃ ^ 2 + w.2 ^ 2 := by rw [hR]; ring
        linear_combination (w.1 ^ 2 - 2 * w.1 * t₃ + t₃ ^ 2 + w.2 ^ 2) * hh
      rw [Complex.norm_def, this, sqrt_one]
    have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hzn]; norm_num
    have hcz : cos z.arg = x := by rw [Complex.cos_arg hz0, hzn, div_one]
    have hsz : sin z.arg = y := by rw [Complex.sin_arg, hzn, div_one]
    refine ⟨(arccos c, z.arg), ⟨⟨hA0, hApi⟩, Complex.arg_mem_Ioc z⟩, ?_⟩
    have e1 : a * x - b * y = w.1 - t₃ := by
      rw [hx, hy]; field_simp; ring
    have e2 : b * x + a * y = w.2 := by
      rw [hx, hy]; field_simp; ring
    refine Prod.ext ?_ ?_
    · simp only [shearMap, cos_add, hcos, hcz, hsz]
      rw [ha, hb] at e1; linear_combination e1
    · simp only [shearMap, sin_add, hcos, hcz, hsz]
      rw [ha, hb] at e2; linear_combination e2

lemma measurableSet_valueSet (t₁ t₂ t₃ : ℝ) : MeasurableSet (valueSet t₁ t₂ t₃) := by
  have h : Measurable fun w : ℝ × ℝ => (w.1 - t₃) ^ 2 + w.2 ^ 2 := by fun_prop
  exact (measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)

lemma bandEnergy_shear (t₁ t₂ t₃ : ℝ) (q : ℝ × ℝ) : bandEnergy t₁ t₂ t₃ (q.1 + q.2, q.2)
    = √((shearMap t₁ t₂ t₃ q).1 ^ 2 + (shearMap t₁ t₂ t₃ q).2 ^ 2) := by
  rw [bandEnergy, Complex.norm_eq_sqrt_sq_add_sq, blochSum_re, blochSum_im]; rfl

/-- Averages over the cell may be taken in the sheared momenta. -/
lemma integral_cell_shear {h : ℝ → ℝ} (hh : Continuous h) (t₁ t₂ t₃ : ℝ) :
    ∫ k in cell, h (bandEnergy t₁ t₂ t₃ k)
      = ∫ q in cell, h (bandEnergy t₁ t₂ t₃ (q.1 + q.2, q.2)) := by
  have hc : Continuous fun k => h (bandEnergy t₁ t₂ t₃ k) :=
    hh.comp (continuous_bandEnergy _ _ _)
  have hc2 : Continuous fun q : ℝ × ℝ => h (bandEnergy t₁ t₂ t₃ (q.1 + q.2, q.2)) :=
    hc.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 + q.2, q.2))
  rw [← integral_cell_swap (fun k => h (bandEnergy t₁ t₂ t₃ k)),
    ← integral_cell_swap (fun q => h (bandEnergy t₁ t₂ t₃ (q.1 + q.2, q.2))),
    integral_cell_iterated (h := fun k => h (bandEnergy t₁ t₂ t₃ k.swap))
      (hc.comp continuous_swap),
    integral_cell_iterated (h := fun k => h (bandEnergy t₁ t₂ t₃ (k.swap.1 + k.swap.2, k.swap.2)))
      (hc2.comp continuous_swap)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  exact (integral_period_shift (g := fun x => h (bandEnergy t₁ t₂ t₃ (x, y)))
    (fun x => congrArg h (bandEnergy_period₁ t₁ t₂ t₃ x y)) y).symm

/-- **Exact density of the Bloch element.** For all positive hoppings and every continuous `h`,
the integral of `h (ε(k))` over the cell equals the integral of `h(|w|) / A(w)` over the values
`w` of the Bloch element. -/
theorem integral_cell_eq_valueSet {h : ℝ → ℝ} (hh : Continuous h) {t₁ t₂ : ℝ}
    (h₁ : 0 < t₁) (h₂ : 0 < t₂) (t₃ : ℝ) :
    IntegrableOn (fun w : ℝ × ℝ => h √(w.1 ^ 2 + w.2 ^ 2) / areaAt t₁ t₂ t₃ w)
        (valueSet t₁ t₂ t₃) ∧
      ∫ k in cell, h (bandEnergy t₁ t₂ t₃ k)
        = ∫ w in valueSet t₁ t₂ t₃, h √(w.1 ^ 2 + w.2 ^ 2) / areaAt t₁ t₂ t₃ w := by
  have hc2 : Continuous fun q : ℝ × ℝ => h (bandEnergy t₁ t₂ t₃ (q.1 + q.2, q.2)) :=
    (hh.comp (continuous_bandEnergy t₁ t₂ t₃)).comp
      (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 + q.2, q.2))
  have hder : ∀ q ∈ shearCell, HasFDerivWithinAt (shearMap t₁ t₂ t₃) (shearDeriv t₁ t₂ q)
      shearCell q := fun q _ => (hasFDerivAt_shearMap t₁ t₂ t₃ q).hasFDerivWithinAt
  have hpt : ∀ q ∈ shearCell, |(shearDeriv t₁ t₂ q).det| •
      (h √((shearMap t₁ t₂ t₃ q).1 ^ 2 + (shearMap t₁ t₂ t₃ q).2 ^ 2)
        / areaAt t₁ t₂ t₃ (shearMap t₁ t₂ t₃ q))
      = 2 * h (bandEnergy t₁ t₂ t₃ (q.1 + q.2, q.2)) := by
    intro q hq
    have hs : 0 < sin q.1 := sin_pos_of_pos_of_lt_pi hq.1.1 hq.1.2
    rw [det_shearDeriv, areaAt_shear h₁ h₂ t₃ hs.le, abs_neg, abs_of_pos (by positivity),
      bandEnergy_shear, smul_eq_mul]
    field_simp
  have hsub : shearCell ⊆ cell := by
    refine prod_mono (fun x hx => ⟨?_, hx.2.le⟩) Ioc_subset_Icc_self
    linarith [hx.1, pi_pos]
  have hi : IntegrableOn (fun q : ℝ × ℝ => 2 * h (bandEnergy t₁ t₂ t₃ (q.1 + q.2, q.2)))
      shearCell :=
    ((continuous_const.mul hc2).continuousOn.integrableOn_compact isCompact_cell).mono_set hsub
  rw [← shearMap_image h₁ h₂ t₃]
  constructor
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_shearCell hder
      (shearMap_injOn h₁ h₂ t₃)]
    exact hi.congr_fun (fun q hq => (hpt q hq).symm) measurableSet_shearCell
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_shearCell hder
      (shearMap_injOn h₁ h₂ t₃), setIntegral_congr_fun measurableSet_shearCell hpt,
      integral_const_mul, integral_cell_shear hh, integral_cell_eq hc2 (fun q => ?_)]
    · congr 1
      refine setIntegral_congr_set ?_
      rw [halfCell, shearCell, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioc_ae_eq_Icc.symm
    · have : ((-q).1 + (-q).2, (-q).2) = -(q.1 + q.2, q.2) := by
        ext <;> simp; ring
      rw [this, bandEnergy_neg]

end GrapheneLowTemp
