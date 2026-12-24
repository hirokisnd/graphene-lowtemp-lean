import GrapheneLowTemp.Defs

/-! # The thermal kernel, and the specific heat as an integral over momentum -/

open MeasureTheory Real Set

namespace GrapheneLowTemp

/-- `x² eˣ / (eˣ + 1)²`: the heat capacity of one electronic level at energy `x T`. -/
noncomputable def kernel (x : ℝ) : ℝ := x ^ 2 * (exp x / (exp x + 1) ^ 2)

lemma continuous_kernel : Continuous kernel := by
  unfold kernel
  refine (continuous_id.pow 2).mul (continuous_exp.div₀ ((continuous_exp.add continuous_const).pow 2)
    fun x => ?_)
  exact (by positivity : (exp x + 1) ^ 2 ≠ 0)

lemma kernel_nonneg (x : ℝ) : 0 ≤ kernel x := by unfold kernel; positivity

lemma kernel_le (x : ℝ) : kernel x ≤ x ^ 2 * exp (-x) := by
  unfold kernel
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
  rw [exp_neg, div_le_iff₀ (by positivity), ← one_div, div_mul_eq_mul_div, le_div_iff₀ (exp_pos x)]
  nlinarith [exp_pos x]

lemma le_kernel {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * exp (-x) / 4 ≤ kernel x := by
  unfold kernel
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
  have h1 : 1 ≤ exp x := one_le_exp hx
  rw [exp_neg, le_div_iff₀ (by positivity), ← one_div, div_div, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith

/-- Polynomial decay, in the form used for dominated convergence. -/
lemma kernel_le_pow {x : ℝ} (hx : 0 ≤ x) : kernel x ≤ 3000 * ((1 + x) ^ 4)⁻¹ := by
  refine (kernel_le x).trans ?_
  have h := pow_div_factorial_le_exp (x := 1 + x) (by linarith) 6
  have h2 : exp (1 + x) = exp 1 * exp x := exp_add 1 x
  have h3 : exp 1 < 2.7182818286 := exp_one_lt_d9
  have h4 : (1 + x) ^ 6 ≤ 2000 * exp x := by
    rw [h2] at h
    have : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [this, div_le_iff₀ (by norm_num)] at h
    nlinarith [exp_pos x]
  rw [exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos x) (by positivity)]
  have h5 : x ^ 2 ≤ (1 + x) ^ 2 := by nlinarith
  calc x ^ 2 * (1 + x) ^ 4 ≤ (1 + x) ^ 2 * (1 + x) ^ 4 := by gcongr
    _ = (1 + x) ^ 6 := by ring
    _ ≤ 3000 * exp x := by nlinarith [exp_pos x]

lemma kernel_le_const {x : ℝ} (hx : 0 ≤ x) : kernel x ≤ 3000 := by
  refine (kernel_le_pow hx).trans ?_
  have : ((1 + x) ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  linarith

/-- If `a ≤ x` then the kernel at `x` is bounded by the decaying function at `a`. -/
lemma kernel_le_pow_of_le {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) :
    kernel x ≤ 3000 * ((1 + a) ^ 4)⁻¹ := by
  refine (kernel_le_pow (ha.trans h)).trans ?_
  gcongr

lemma continuous_blochSum (t₁ t₂ t₃ : ℝ) : Continuous (blochSum t₁ t₂ t₃) := by
  unfold blochSum; fun_prop

lemma continuous_bandEnergy (t₁ t₂ t₃ : ℝ) : Continuous (bandEnergy t₁ t₂ t₃) :=
  (continuous_blochSum t₁ t₂ t₃).norm

lemma bandEnergy_nonneg (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) : 0 ≤ bandEnergy t₁ t₂ t₃ k := norm_nonneg _

lemma isCompact_cell : IsCompact cell := isCompact_Icc.prod isCompact_Icc

lemma measurableSet_cell : MeasurableSet cell := measurableSet_Icc.prod measurableSet_Icc

lemma continuous_fermi : Continuous fermi := by
  unfold fermi
  exact continuous_const.div₀ (by fun_prop) fun x => by positivity

/-- At zero chemical potential the two bands together hold exactly one electron per spin and
momentum at every temperature: the system stays at half filling. -/
lemma fermi_add_fermi_neg (x : ℝ) : fermi x + fermi (-x) = 1 := by
  unfold fermi
  rw [exp_neg]
  have := exp_pos x
  field_simp
  ring

/-- The two eigenvalues of the Bloch Hamiltonian are `±ε(k)`. -/
theorem blochHamiltonian_charpoly (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) :
    (blochHamiltonian t₁ t₂ t₃ k).charpoly
      = (Polynomial.X - Polynomial.C (bandEnergy t₁ t₂ t₃ k : ℂ))
        * (Polynomial.X - Polynomial.C (-bandEnergy t₁ t₂ t₃ k : ℂ)) := by
  have h : blochSum t₁ t₂ t₃ k * star (blochSum t₁ t₂ t₃ k)
      = (bandEnergy t₁ t₂ t₃ k : ℂ) * bandEnergy t₁ t₂ t₃ k := by
    rw [bandEnergy, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [Matrix.charpoly_fin_two]
  simp only [blochHamiltonian, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  rw [h]
  simp only [map_neg, map_mul, map_sub, map_add, map_zero]
  ring

lemma hasDerivAt_level (e : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun T => e * fermi (e / T) + (-e) * fermi (-e / T)) (2 * kernel (e / T)) T := by
  have key : ∀ e : ℝ, HasDerivAt (fun T => e * fermi (e / T)) (kernel (e / T)) T := by
    intro e
    have h1 : HasDerivAt (fun T : ℝ => e / T) (-e / T ^ 2) T := by
      refine ((hasDerivAt_const T e).fun_div (hasDerivAt_id' T) hT.ne').congr_deriv ?_
      simp
    have h2 := ((h1.exp.add_const 1).inv (by positivity)).const_mul e
    unfold fermi
    simp only [one_div]
    refine h2.congr_deriv ?_
    unfold kernel
    have := exp_pos (e / T)
    field_simp
  have h := (key e).add (key (-e))
  refine h.congr_deriv ?_
  have : kernel (-e / T) = kernel (e / T) := by
    unfold kernel
    rw [neg_div, exp_neg]
    have := exp_pos (e / T)
    field_simp
    ring
  rw [this]; ring

/-- The specific heat is the momentum average of the kernel. -/
theorem hasDerivAt_energyPerCell (t₁ t₂ t₃ : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (energyPerCell t₁ t₂ t₃)
      ((π ^ 2)⁻¹ * ∫ k in cell, kernel (bandEnergy t₁ t₂ t₃ k / T)) T := by
  have hc := continuous_bandEnergy t₁ t₂ t₃
  have hcont : ∀ T : ℝ, Continuous fun k => bandEnergy t₁ t₂ t₃ k * fermi (bandEnergy t₁ t₂ t₃ k / T)
      + (-bandEnergy t₁ t₂ t₃ k) * fermi (-bandEnergy t₁ t₂ t₃ k / T) := fun T =>
    (hc.mul (continuous_fermi.comp (hc.div_const T))).add
      (hc.neg.mul (continuous_fermi.comp (hc.neg.div_const T)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict cell)
    (F := fun T k => bandEnergy t₁ t₂ t₃ k * fermi (bandEnergy t₁ t₂ t₃ k / T)
      + (-bandEnergy t₁ t₂ t₃ k) * fermi (-bandEnergy t₁ t₂ t₃ k / T))
    (F' := fun T k => 2 * kernel (bandEnergy t₁ t₂ t₃ k / T))
    (bound := fun _ => 6000) (x₀ := T) (Ioi_mem_nhds hT)
    (Filter.Eventually.of_forall fun T => (hcont T).aestronglyMeasurable)
    ((hcont T).continuousOn.integrableOn_compact isCompact_cell)
    ((continuous_const.mul (continuous_kernel.comp (hc.div_const T))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k T' hT' => by
      have h0 : 0 ≤ bandEnergy t₁ t₂ t₃ k / T' :=
        div_nonneg (bandEnergy_nonneg _ _ _ _) (le_of_lt hT')
      rw [Real.norm_of_nonneg (by have := kernel_nonneg (bandEnergy t₁ t₂ t₃ k / T'); positivity)]
      linarith [kernel_le_const h0])
    (continuousOn_const.integrableOn_compact isCompact_cell)
    (Filter.Eventually.of_forall fun k T' hT' => hasDerivAt_level _ hT')
  refine (h.2.const_mul (2 * ((2 * π) ^ 2)⁻¹)).congr_deriv ?_
  rw [integral_const_mul]
  have := pi_pos
  field_simp

theorem specificHeat_eq (t₁ t₂ t₃ : ℝ) {T : ℝ} (hT : 0 < T) :
    specificHeat t₁ t₂ t₃ T
      = (π ^ 2)⁻¹ * ∫ k in cell, kernel (bandEnergy t₁ t₂ t₃ k / T) :=
  (hasDerivAt_energyPerCell t₁ t₂ t₃ hT).deriv

end GrapheneLowTemp
