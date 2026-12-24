import GrapheneLowTemp.Integrals

/-! # The semimetal phase: two Dirac cones and the `T²` law -/

open MeasureTheory Real Set Filter Topology

namespace GrapheneLowTemp

/-- The properties of a thermal weight `φ(ε/T)` that the low-temperature limits use. -/
structure IsThermalWeight (φ : ℝ → ℝ) : Prop where
  continuous : Continuous φ
  nonneg : ∀ x, 0 ≤ φ x
  decay : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ x → φ x ≤ M * ((1 + x) ^ 4)⁻¹

lemma IsThermalWeight.le_of_le {φ : ℝ → ℝ} (_ : IsThermalWeight φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, 0 ≤ x → φ x ≤ M * ((1 + x) ^ 4)⁻¹) {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) :
    φ x ≤ M * ((1 + a) ^ 4)⁻¹ := by
  refine (hM x (ha.trans h)).trans ?_
  gcongr

lemma isThermalWeight_kernel : IsThermalWeight kernel :=
  ⟨continuous_kernel, kernel_nonneg, 3000, by norm_num, fun _ => kernel_le_pow⟩

/-! ### One cone -/

/-- Near a nondegenerate zero the function grows at least linearly, on a whole compact set on which
that zero is the only one. -/
lemma exists_linear_lower_bound {f : ℝ × ℝ → ℂ} (hf : Continuous f) {R : Set (ℝ × ℝ)}
    (hR : IsCompact R) {K : ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℂ} (hL : HasFDerivAt f L K)
    (hinj : Function.Injective L) (hK : f K = 0) (huniq : ∀ k ∈ R, f k = 0 → k = K) :
    ∃ c > 0, ∀ k ∈ R, c * ‖k - K‖ ≤ ‖f k‖ := by
  obtain ⟨C, hC, hanti⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hLb : ∀ q, ‖q‖ ≤ C * ‖L q‖ := fun q => by
    simpa using hanti.le_mul_norm_sub q 0
  have hloc := hL.isLittleO.def (show (0 : ℝ) < 1 / (2 * C) by positivity)
  obtain ⟨U, hU, hUo, hKU⟩ := eventually_nhds_iff.1 hloc
  have hnear : ∀ k ∈ U, 1 / (2 * C) * ‖k - K‖ ≤ ‖f k‖ := by
    intro k hk
    have h1 := hU k hk
    rw [hK, sub_zero] at h1
    have h2 := hLb (k - K)
    have h3 : ‖L (k - K)‖ ≤ ‖f k‖ + ‖f k - L (k - K)‖ := by
      have := norm_sub_le (f k) (f k - L (k - K))
      simpa using this
    have h4 : ‖k - K‖ / C ≤ ‖L (k - K)‖ := by rw [div_le_iff₀ hC']; linarith
    have h5 : ‖k - K‖ / C = 2 * (1 / (2 * C) * ‖k - K‖) := by field_simp
    linarith
  rcases (R \ U).eq_empty_or_nonempty with he | hne
  · refine ⟨1 / (2 * C), by positivity, fun k hk => hnear k ?_⟩
    by_contra h
    exact (he ▸ (⟨hk, h⟩ : k ∈ R \ U) : k ∈ (∅ : Set (ℝ × ℝ)))
  · have hpos : ∀ k ∈ R \ U, 0 < ‖k - K‖ := fun k hk =>
      norm_pos_iff.2 (sub_ne_zero.2 fun h => hk.2 (h ▸ hKU))
    have hcont : ContinuousOn (fun k => ‖f k‖ / ‖k - K‖) (R \ U) :=
      hf.norm.continuousOn.div (by fun_prop) fun k hk => (hpos k hk).ne'
    obtain ⟨m, hm, hmin⟩ := (hR.diff hUo).exists_isMinOn hne hcont
    have hm0 : 0 < ‖f m‖ / ‖m - K‖ :=
      div_pos (norm_pos_iff.2 fun h => hm.2 (huniq m hm.1 h ▸ hKU)) (hpos m hm)
    refine ⟨min (1 / (2 * C)) (‖f m‖ / ‖m - K‖), lt_min (by positivity) hm0, fun k hk => ?_⟩
    by_cases hkU : k ∈ U
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hnear k hkU)
    · have h1 : ‖f m‖ / ‖m - K‖ ≤ ‖f k‖ / ‖k - K‖ := hmin ⟨hk, hkU⟩
      rw [le_div_iff₀ (hpos k ⟨hk, hkU⟩)] at h1
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans h1

/-- Low-temperature contribution of a region that contains one conical zero. -/
lemma cone_limit {φ : ℝ → ℝ} (hφ : IsThermalWeight φ) {f : ℝ × ℝ → ℂ} (hf : Continuous f) {R : Set (ℝ × ℝ)}
    (hR : MeasurableSet R) {K : ℝ × ℝ} (hKR : R ∈ 𝓝 K) {L : ℝ × ℝ →L[ℝ] ℂ}
    (hL : HasFDerivAt f L K) (hK : f K = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ k ∈ R, c * ‖k - K‖ ≤ ‖f k‖) :
    Tendsto (fun T : ℝ => (∫ k in R, φ (‖f k‖ / T)) / T ^ 2) (𝓝[>] 0)
      (𝓝 (∫ q, φ ‖L q‖)) := by
  obtain ⟨M, hM0, hM⟩ := hφ.decay
  have hsub : ∀ T : ℝ, 0 < T → (∫ k in R, φ (‖f k‖ / T)) / T ^ 2
      = ∫ q : ℝ × ℝ, R.indicator (fun k => φ (‖f k‖ / T)) (K + T • q) := by
    intro T hT
    have h1 := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ))
      (fun q => R.indicator (fun k => φ (‖f k‖ / T)) (K + q)) T
    rw [h1, integral_add_left_eq_self (fun k => R.indicator (fun k => φ (‖f k‖ / T)) k) K,
      integral_indicator hR]
    simp only [Module.finrank_prod, Module.finrank_self, smul_eq_mul]
    rw [abs_of_nonneg (by positivity)]
    norm_num
    field_simp
  refine Tendsto.congr' (f₁ := fun T : ℝ =>
    ∫ q : ℝ × ℝ, R.indicator (fun k => φ (‖f k‖ / T)) (K + T • q)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT using (hsub T hT).symm
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q : ℝ × ℝ => M * ((1 + c * ‖q‖) ^ 4)⁻¹) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun T => ?_
    have h1 : Measurable (R.indicator (fun k => φ (‖f k‖ / T))) :=
      (hφ.continuous.comp (hf.norm.div_const T)).measurable.indicator hR
    exact (h1.comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have hT' : (0 : ℝ) < T := hT
    refine Eventually.of_forall fun q => ?_
    by_cases hq : K + T • q ∈ R
    · rw [indicator_of_mem hq, Real.norm_of_nonneg (hφ.nonneg _)]
      refine hφ.le_of_le hM0 hM (by positivity) ?_
      have h1 := hlow _ hq
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hT'.le] at h1
      rw [le_div_iff₀ hT']
      linarith
    · rw [indicator_of_notMem hq, norm_zero]
      positivity
  · have h1 := integrable_one_add_norm (E := ℝ × ℝ) (μ := volume) (r := 4)
      (by simp [Module.finrank_prod]; norm_num)
    have h2 := (h1.comp_smul hc.ne').const_mul M
    refine h2.congr (Eventually.of_forall fun q => ?_)
    simp only
    rw [norm_smul, Real.norm_of_nonneg hc.le, rpow_neg (by positivity),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
  · refine Eventually.of_forall fun q => ?_
    have hcurve : HasDerivAt (fun t : ℝ => K + t • q) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add K
    have hder : HasDerivAt (fun t : ℝ => f (K + t • q)) (L q) 0 :=
      HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (l := f) (by simpa using hL) hcurve
    have hs := hasDerivAt_iff_tendsto_slope_zero.1 hder
    simp only [zero_add, zero_smul, add_zero, hK, sub_zero] at hs
    have hs' : Tendsto (fun t : ℝ => ‖f (K + t • q)‖ / t) (𝓝[>] 0) (𝓝 ‖L q‖) := by
      refine (hs.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).norm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht'.le, inv_mul_eq_div]
    refine ((hφ.continuous.tendsto _).comp hs').congr' ?_
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), K + t • q ∈ R := by
      have h1 : Tendsto (fun t : ℝ => K + t • q) (𝓝[>] 0) (𝓝 K) := by
        have h2 : Continuous fun t : ℝ => K + t • q := by fun_prop
        have h3 := h2.tendsto 0
        simp only [zero_smul, add_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      exact h1.eventually hKR
    filter_upwards [hmem] with t ht
    simp [indicator_of_mem ht]

/-- A real-linear map from momentum space to the complex plane, given by the images of the two
coordinate vectors. -/
noncomputable def coneMap (z w : ℂ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight z + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w

lemma coneMap_apply (z w : ℂ) (q : ℝ × ℝ) : coneMap z w q = q.1 * z + q.2 * w := by
  simp [coneMap]

/-- Linear change of variables in the plane. -/
lemma integral_comp_matrix {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) {a b c d : ℝ}
    (hd : a * d - b * c ≠ 0) :
    ∫ q : ℝ × ℝ, φ (a * q.1 + b * q.2, c * q.1 + d * q.2) = |a * d - b * c|⁻¹ * ∫ q, φ q := by
  have hdet : LinearMap.det (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![a, b; c, d])
      = a * d - b * c := by
    rw [LinearMap.det_toLin, Matrix.det_fin_two_of]
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ))
    (hdet ▸ hd : LinearMap.det (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![a, b; c, d]) ≠ 0)
  have h2 : ⇑(Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![a, b; c, d])
      = fun q : ℝ × ℝ => (a * q.1 + b * q.2, c * q.1 + d * q.2) := by
    funext q; rw [Matrix.toLin_finTwoProd_apply]
  rw [h2, hdet] at h1
  rw [← integral_map (φ := fun q : ℝ × ℝ => (a * q.1 + b * q.2, c * q.1 + d * q.2)) (f := φ)
    (by fun_prop) hφ.aestronglyMeasurable, h1, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul]

lemma integral_cone {φ : ℝ → ℝ} (hφ : Continuous φ) {z w : ℂ}
    (hd : z.re * w.im - w.re * z.im ≠ 0) :
    ∫ q, φ ‖coneMap z w q‖
      = |z.re * w.im - w.re * z.im|⁻¹ * (2 * π * ∫ x in Ioi (0 : ℝ), x * φ x) := by
  have hm : Measurable fun p : ℝ × ℝ => φ ‖Complex.measurableEquivRealProd.symm p‖ :=
    hφ.measurable.comp
      (measurable_norm.comp Complex.measurableEquivRealProd.symm.measurable)
  have h1 := integral_comp_matrix hm hd
  have h2 : ∫ p : ℝ × ℝ, φ ‖Complex.measurableEquivRealProd.symm p‖ = ∫ w : ℂ, φ ‖w‖ :=
    Complex.volume_preserving_equiv_real_prod.symm.integral_comp' (g := fun w : ℂ => φ ‖w‖)
  rw [h2, integral_radial] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only
  congr 2
  rw [coneMap_apply]
  apply Complex.ext <;> simp [Complex.measurableEquivRealProd] <;> ring

lemma coneMap_injective {z w : ℂ} (hd : z.re * w.im - w.re * z.im ≠ 0) :
    Function.Injective (coneMap z w) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  rw [coneMap_apply] at hq
  have h1 := congrArg Complex.re hq
  have h2 := congrArg Complex.im hq
  simp at h1 h2
  have h3 : q.1 * (z.re * w.im - w.re * z.im) = 0 := by linear_combination w.im * h1 - w.re * h2
  have h4 : q.2 * (z.re * w.im - w.re * z.im) = 0 := by linear_combination z.re * h2 - z.im * h1
  exact Prod.ext ((mul_eq_zero.1 h3).resolve_right hd) ((mul_eq_zero.1 h4).resolve_right hd)

/-! ### Time reversal: the cell is two copies of its right half -/

/-- The half of the cell with `0 ≤ k₁`. -/
noncomputable def halfCell : Set (ℝ × ℝ) := Icc 0 π ×ˢ Icc (-π) π

lemma isCompact_halfCell : IsCompact halfCell := isCompact_Icc.prod isCompact_Icc

lemma measurableSet_halfCell : MeasurableSet halfCell := measurableSet_Icc.prod measurableSet_Icc

lemma blochSum_neg (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) :
    blochSum t₁ t₂ t₃ (-k) = star (blochSum t₁ t₂ t₃ k) := by
  simp [blochSum, ← Complex.exp_conj]

lemma bandEnergy_neg (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) :
    bandEnergy t₁ t₂ t₃ (-k) = bandEnergy t₁ t₂ t₃ k := by
  rw [bandEnergy, blochSum_neg, norm_star, bandEnergy]

lemma integral_cell_eq {h : ℝ × ℝ → ℝ} (hh : Continuous h) (hs : ∀ k, h (-k) = h k) :
    ∫ k in cell, h k = 2 * ∫ k in halfCell, h k := by
  have hpi := pi_pos
  have hU : cell = (Ico (-π) 0 ×ˢ Icc (-π) π) ∪ halfCell := by
    rw [halfCell, ← union_prod, Ico_union_Icc_eq_Icc (by linarith) hpi.le, cell]
  have hd : Disjoint (Ico (-π) 0 ×ˢ Icc (-π) π) halfCell := by
    refine Set.disjoint_left.2 fun k h1 h2 => ?_
    exact absurd h1.1.2 (not_lt.2 h2.1.1)
  have hi : IntegrableOn h cell := hh.continuousOn.integrableOn_compact isCompact_cell
  have h1 : ∫ k in Ico (-π) 0 ×ˢ Icc (-π) π, h k = ∫ k in halfCell, h k := by
    have h2 := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding h (Ico (-π) 0 ×ˢ Icc (-π) π)
    rw [← h2]
    simp only [hs]
    refine setIntegral_congr_set ?_
    have h3 : (Neg.neg ⁻¹' (Ico (-π) 0 ×ˢ Icc (-π) π) : Set (ℝ × ℝ)) = Ioc 0 π ×ˢ Icc (-π) π := by
      ext k
      simp only [mem_preimage, mem_prod, mem_Ico, mem_Icc, mem_Ioc, Prod.fst_neg, Prod.snd_neg]
      constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    rw [h3, halfCell, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc (by rfl)
  rw [hU, setIntegral_union hd measurableSet_halfCell
    (hi.mono_set (hU ▸ subset_union_left)) (hi.mono_set (hU ▸ subset_union_right)), h1]
  ring

/-! ### The Dirac points of the lattice -/

lemma blochSum_re (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) :
    (blochSum t₁ t₂ t₃ k).re = t₁ * cos k.1 + t₂ * cos k.2 + t₃ := by
  simp [blochSum, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma blochSum_im (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) :
    (blochSum t₁ t₂ t₃ k).im = t₁ * sin k.1 + t₂ * sin k.2 := by
  simp [blochSum, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma blochSum_eq_zero_iff (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) : blochSum t₁ t₂ t₃ k = 0 ↔
    t₁ * cos k.1 + t₂ * cos k.2 + t₃ = 0 ∧ t₁ * sin k.1 + t₂ * sin k.2 = 0 := by
  rw [Complex.ext_iff, blochSum_re, blochSum_im]; rfl

lemma hasFDerivAt_blochSum (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) :
    HasFDerivAt (blochSum t₁ t₂ t₃)
      (coneMap (t₁ * Complex.exp (k.1 * Complex.I) * Complex.I)
        (t₂ * Complex.exp (k.2 * Complex.I) * Complex.I)) k := by
  have key : ∀ (t x : ℝ), HasDerivAt (fun x : ℝ => (t : ℂ) * Complex.exp (x * Complex.I))
      (t * Complex.exp (x * Complex.I) * Complex.I) x := by
    intro t x
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
    exact (h1.cexp.const_mul (t : ℂ)).congr_deriv (by ring)
  have h1 := (key t₁ k.1).hasFDerivAt.comp k (hasFDerivAt_fst (𝕜 := ℝ) (p := k))
  have h2 := (key t₂ k.2).hasFDerivAt.comp k (hasFDerivAt_snd (𝕜 := ℝ) (p := k))
  refine ((h1.add h2).add_const (t₃ : ℂ)).congr_fderiv ?_
  ext <;> simp [coneMap]

/-- In the semimetal phase the right half of the cell contains exactly one zero of the band energy.
It lies in the interior. -/
lemma exists_dirac_point {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (h₁₂ : t₃ < t₁ + t₂) (h₂₃ : t₁ < t₂ + t₃) (h₁₃ : t₂ < t₁ + t₃) :
    ∃ K ∈ Ioo 0 π ×ˢ Ioo (-π) π, blochSum t₁ t₂ t₃ K = 0
      ∧ (∀ k ∈ halfCell, blochSum t₁ t₂ t₃ k = 0 → k = K)
      ∧ t₁ * t₃ * sin K.1 = 2 * triangleArea t₁ t₂ t₃ := by
  have hpi := pi_pos
  set c := (t₂ ^ 2 - t₁ ^ 2 - t₃ ^ 2) / (2 * t₁ * t₃) with hc
  have hcm : c * (2 * t₁ * t₃) = t₂ ^ 2 - t₁ ^ 2 - t₃ ^ 2 := by rw [hc]; field_simp
  have h13 : 0 < 2 * t₁ * t₃ := by positivity
  have hc1 : -1 < c := by
    rw [hc, lt_div_iff₀ h13]; nlinarith
  have hc2 : c < 1 := by
    rw [hc, div_lt_iff₀ h13]; nlinarith
  have hcos : cos (arccos c) = c := cos_arccos hc1.le hc2.le
  have hA0 : 0 < arccos c := arccos_pos.2 hc2
  have hApi : arccos c < π := by
    refine lt_of_le_of_ne (arccos_le_pi c) fun h => ?_
    rw [h, cos_pi] at hcos; linarith
  have hsin : 0 < sin (arccos c) := sin_pos_of_pos_of_lt_pi hA0 hApi
  have hsq := sin_sq_add_cos_sq (arccos c)
  rw [hcos] at hsq
  set s := sin (arccos c) with hs
  -- the second momentum
  set w : ℂ := ⟨-(t₁ * c + t₃) / t₂, -(t₁ * s) / t₂⟩ with hw
  have hwn : ‖w‖ = 1 := by
    have : Complex.normSq w = 1 := by
      rw [Complex.normSq_mk]
      field_simp
      nlinarith
    rw [Complex.norm_def, this, sqrt_one]
  have hw0 : w ≠ 0 := by rw [← norm_pos_iff, hwn]; norm_num
  have hcosB : cos w.arg = -(t₁ * c + t₃) / t₂ := by rw [Complex.cos_arg hw0, hwn, div_one]
  have hsinB : sin w.arg = -(t₁ * s) / t₂ := by rw [Complex.sin_arg, hwn, div_one]
  have hsinB' : sin w.arg < 0 := by
    rw [hsinB]; exact div_neg_of_neg_of_pos (by nlinarith) h₂
  refine ⟨(arccos c, w.arg), ⟨⟨hA0, hApi⟩, Complex.neg_pi_lt_arg w, ?_⟩, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_
    simp only at h
    rw [h, sin_pi] at hsinB'; exact lt_irrefl _ hsinB'
  · rw [blochSum_eq_zero_iff]
    simp only
    rw [hcosB, hsinB, hcos, ← hs]
    constructor <;> field_simp <;> ring
  · intro k hk hz
    rw [blochSum_eq_zero_iff] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have e1 := sin_sq_add_cos_sq k.1
    have e2 := sin_sq_add_cos_sq k.2
    have hk1 : cos k.1 = c := by
      rw [hc, eq_div_iff h13.ne']
      have a1 : (t₂ * cos k.2) ^ 2 = (t₁ * cos k.1 + t₃) ^ 2 := by
        rw [show t₂ * cos k.2 = -(t₁ * cos k.1 + t₃) by linarith]; ring
      have a2 : (t₂ * sin k.2) ^ 2 = (t₁ * sin k.1) ^ 2 := by
        rw [show t₂ * sin k.2 = -(t₁ * sin k.1) by linarith]; ring
      linear_combination -a1 - a2 + t₂ ^ 2 * e2 - t₁ ^ 2 * e1
    have hk1' : k.1 = arccos c := by rw [← hk1, arccos_cos hk.1.1 hk.1.2]
    have hc' : cos k.2 = cos w.arg := by
      rw [hcosB, eq_div_iff h₂.ne', ← hk1]; linarith
    have hs' : sin k.2 = sin w.arg := by
      rw [hsinB, eq_div_iff h₂.ne', hs, ← hk1']; linarith
    have hk2 : k.2 = w.arg := by
      have hne : k.2 ≠ -π := fun h => by
        rw [h, sin_neg, sin_pi] at hs'; linarith
      have hI : k.2 ∈ Ioc (-π) π := ⟨lt_of_le_of_ne hk.2.1 hne.symm, hk.2.2⟩
      have h1 := Complex.arg_cos_add_sin_mul_I hI
      have h2 := Complex.arg_cos_add_sin_mul_I (Complex.arg_mem_Ioc w)
      rw [← h1, ← h2, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc', hs']
      simp
    exact Prod.ext hk1' hk2
  · simp only
    rw [triangleArea, ← hs]
    have h4 : (t₁ + t₂ + t₃) * (-t₁ + t₂ + t₃) * (t₁ - t₂ + t₃) * (t₁ + t₂ - t₃)
        = (2 * (t₁ * t₃ * s)) ^ 2 := by
      linear_combination (-4 * t₁ ^ 2 * t₃ ^ 2) * hsq
        + (2 * t₁ * t₃ * c + (t₂ ^ 2 - t₁ ^ 2 - t₃ ^ 2)) * hcm
    rw [h4, sqrt_sq (by positivity)]
    ring

/-- **Semimetal phase, any thermal weight.** The momentum integral of `φ(ε(k)/T)` is asymptotic to
`(2π/S) (∫₀^∞ x φ(x) dx) T²`. The hoppings enter only through the triangle area `S`. -/
theorem semimetal_average {φ : ℝ → ℝ} (hφ : IsThermalWeight φ) {t₁ t₂ t₃ : ℝ}
    (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (h₁₂ : t₃ < t₁ + t₂) (h₂₃ : t₁ < t₂ + t₃) (h₁₃ : t₂ < t₁ + t₃) :
    Tendsto (fun T => (∫ k in cell, φ (bandEnergy t₁ t₂ t₃ k / T)) / T ^ 2) (𝓝[>] 0)
      (𝓝 (2 * π / triangleArea t₁ t₂ t₃ * ∫ x in Ioi (0 : ℝ), x * φ x)) := by
  obtain ⟨K, hKi, hK0, huniq, harea⟩ := exists_dirac_point h₁ h₂ h₃ h₁₂ h₂₃ h₁₃
  have hsin : 0 < sin K.1 := sin_pos_of_pos_of_lt_pi hKi.1.1 hKi.1.2
  have hS : 0 < triangleArea t₁ t₂ t₃ := by
    have : 0 < t₁ * t₃ * sin K.1 := by positivity
    linarith
  set z : ℂ := t₁ * Complex.exp (K.1 * Complex.I) * Complex.I with hz
  set w : ℂ := t₂ * Complex.exp (K.2 * Complex.I) * Complex.I with hw
  obtain ⟨e1, e2⟩ := (blochSum_eq_zero_iff _ _ _ _).1 hK0
  have hdet : z.re * w.im - w.re * z.im = 2 * triangleArea t₁ t₂ t₃ := by
    rw [← harea]
    simp only [hz, hw, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    linear_combination (-(t₁ * sin K.1)) * e1 + (t₁ * cos K.1) * e2
  have hd : z.re * w.im - w.re * z.im ≠ 0 := by rw [hdet]; positivity
  have hder := hasFDerivAt_blochSum t₁ t₂ t₃ K
  obtain ⟨c, hc, hlow⟩ := exists_linear_lower_bound (continuous_blochSum t₁ t₂ t₃)
    isCompact_halfCell hder (coneMap_injective hd) hK0 huniq
  have hnhds : halfCell ∈ 𝓝 K :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hKi)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hlim := (cone_limit hφ (continuous_blochSum t₁ t₂ t₃) measurableSet_halfCell hnhds hder hK0
    hc hlow).const_mul 2
  rw [integral_cone hφ.continuous hd, hdet, abs_of_pos (by positivity)] at hlim
  have hval : 2 * ((2 * triangleArea t₁ t₂ t₃)⁻¹ * (2 * π * ∫ x in Ioi (0 : ℝ), x * φ x))
      = 2 * π / triangleArea t₁ t₂ t₃ * ∫ x in Ioi (0 : ℝ), x * φ x := by
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [integral_cell_eq (h := fun k => φ (bandEnergy t₁ t₂ t₃ k / T))
    (hφ.continuous.comp ((continuous_bandEnergy t₁ t₂ t₃).div_const T))
    (fun k => by simp only [bandEnergy_neg])]
  simp only [bandEnergy]
  ring

/-- **Semimetal phase.** If the three hoppings satisfy the strict triangle inequalities, the
electronic specific heat per unit cell obeys `C(T) / T² → 9 ζ(3) / (π S)`, where `S` is the area of
the triangle whose sides are the three hoppings. -/
theorem specificHeat_semimetal {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (h₁₂ : t₃ < t₁ + t₂) (h₂₃ : t₁ < t₂ + t₃) (h₁₃ : t₂ < t₁ + t₃) :
    Tendsto (fun T => specificHeat t₁ t₂ t₃ T / T ^ 2) (𝓝[>] 0)
      (𝓝 (9 * zetaSum 3 / (π * triangleArea t₁ t₂ t₃))) := by
  have h := (semimetal_average isThermalWeight_kernel h₁ h₂ h₃ h₁₂ h₂₃ h₁₃).const_mul (π ^ 2)⁻¹
  rw [integral_mul_kernel] at h
  have e : (π ^ 2)⁻¹ * (2 * π / triangleArea t₁ t₂ t₃ * (9 / 2 * zetaSum 3))
      = 9 * zetaSum 3 / (π * triangleArea t₁ t₂ t₃) := by
    have := pi_pos
    rw [div_mul_eq_mul_div, ← mul_div_assoc, mul_comm π (triangleArea _ _ _),
      ← div_div, div_right_comm]
    congr 1
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [specificHeat_eq _ _ _ hT, mul_div_assoc]

end GrapheneLowTemp
