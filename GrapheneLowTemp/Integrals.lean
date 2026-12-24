import GrapheneLowTemp.Kernel

/-! # Exact values of the thermal integrals -/

open MeasureTheory Real Set

namespace GrapheneLowTemp

lemma summable_zetaSum {s : ℝ} (hs : 1 < s) : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hs)
  simpa using this

lemma zetaSum_pos {s : ℝ} (hs : 1 < s) : 0 < zetaSum s :=
  (summable_zetaSum hs).tsum_pos (fun n => by positivity) 0 (by simp)

/-- `zetaSum` is the Riemann zeta function. -/
theorem zetaSum_eq_riemannZeta {s : ℝ} (hs : 1 < s) : (zetaSum s : ℂ) = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs), zetaSum, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
  push_cast; rfl

lemma bose_moment {s : ℝ} (hs : 1 < s) :
    ∫ x in Ioi (0 : ℝ), x ^ s * (exp x / (exp x - 1) ^ 2) = Gamma (s + 1) * zetaSum s := by
  have hval : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), ((n : ℝ) + 1) * (x ^ s * exp (-(((n : ℝ) + 1) * x)))
      = Gamma (s + 1) * (1 / ((n : ℝ) + 1) ^ s) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [integral_const_mul]
    have := integral_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (by linarith) hn
    rw [add_sub_cancel_right] at this
    rw [this, one_div, inv_rpow hn.le, rpow_add_one hn.ne']
    field_simp
  have hint : ∀ n : ℕ, IntegrableOn
      (fun x : ℝ => ((n : ℝ) + 1) * (x ^ s * exp (-(((n : ℝ) + 1) * x)))) (Ioi 0) := by
    intro n
    by_contra h
    have h0 := hval n
    rw [integral_undef h] at h0
    have : 0 < Gamma (s + 1) * (1 / ((n : ℝ) + 1) ^ s) :=
      mul_pos (Gamma_pos_of_pos (by linarith)) (by positivity)
    linarith
  have hnorm : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), ‖((n : ℝ) + 1) * (x ^ s * exp (-(((n : ℝ) + 1) * x)))‖
      = Gamma (s + 1) * (1 / ((n : ℝ) + 1) ^ s) := by
    intro n
    rw [← hval n]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : (0 : ℝ) < x := hx
    exact Real.norm_of_nonneg (by positivity)
  have key := hasSum_integral_of_summable_integral_norm hint
    (by simp_rw [hnorm]; exact (summable_zetaSum hs).mul_left _)
  simp_rw [hval] at key
  rw [zetaSum, ← tsum_mul_left, key.tsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0 : ℝ) < x := hx
  have hr : ‖exp (-x)‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_lt_one_iff.2 (by linarith)
  have h1 : 1 < exp x := one_lt_exp_iff.2 hx'
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h' := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero] at h'
  have h'' := h'.mul_left (x ^ s)
  have e : x ^ s * (exp x / (exp x - 1) ^ 2) = x ^ s * (exp (-x) / (1 - exp (-x)) ^ 2) := by
    congr 1
    rw [exp_neg]
    have : exp x - 1 ≠ 0 := by linarith
    have : exp x ≠ 0 := by positivity
    field_simp
  rw [e, ← h''.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← exp_natCast_mul]
  push_cast
  rw [mul_neg]
  ring

lemma bose_integrable {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun x : ℝ => x ^ s * (exp x / (exp x - 1) ^ 2)) (Ioi 0) := by
  by_contra h
  have h0 := bose_moment hs
  rw [integral_undef h] at h0
  have := mul_pos (Gamma_pos_of_pos (by linarith : 0 < s + 1)) (zetaSum_pos hs)
  linarith

/-- Moments of the derivative of the Fermi function. -/
theorem fermi_moment {s : ℝ} (hs : 1 < s) :
    ∫ x in Ioi (0 : ℝ), x ^ s * (exp x / (exp x + 1) ^ 2)
      = (1 - 2 ^ (1 - s)) * (Gamma (s + 1) * zetaSum s) := by
  have hcomp := integral_comp_mul_left_Ioi
    (fun x : ℝ => x ^ s * (exp x / (exp x - 1) ^ 2)) 0 (two_pos : (0 : ℝ) < 2)
  have hcompi := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => x ^ s * (exp x / (exp x - 1) ^ 2)) 0 (two_pos : (0 : ℝ) < 2)).2
    (by simpa using bose_integrable hs)
  rw [mul_zero, bose_moment hs] at hcomp
  have e : ∀ x ∈ Ioi (0 : ℝ), x ^ s * (exp x / (exp x + 1) ^ 2)
      = x ^ s * (exp x / (exp x - 1) ^ 2)
        - 4 * 2 ^ (-s) * ((2 * x) ^ s * (exp (2 * x) / (exp (2 * x) - 1) ^ 2)) := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    have h1 : 1 < exp x := one_lt_exp_iff.2 hx'
    have h2 : exp (2 * x) = exp x ^ 2 := by rw [← exp_natCast_mul]; norm_num
    rw [mul_rpow (by norm_num) hx'.le, h2, rpow_neg (by norm_num)]
    have h3 : exp x - 1 ≠ 0 := by linarith
    have h4 : exp x + 1 ≠ 0 := by linarith
    have h5 : exp x ^ 2 - 1 ≠ 0 := by nlinarith
    have h6 : (2 : ℝ) ^ s ≠ 0 := by positivity
    have h7 : exp x ^ 2 - 1 = (exp x - 1) * (exp x + 1) := by ring
    rw [h7]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_sub (bose_integrable hs)
    (hcompi.const_mul _), integral_const_mul, hcomp, bose_moment hs, smul_eq_mul,
    sub_eq_add_neg 1 s, rpow_add (by norm_num), rpow_one]
  ring

lemma integral_mul_kernel : ∫ x in Ioi (0 : ℝ), x * kernel x = 9 / 2 * zetaSum 3 := by
  have h := fermi_moment (s := 3) (by norm_num)
  have h4 : Gamma ((3 : ℝ) + 1) = 6 := by
    have := Gamma_nat_eq_factorial 3
    norm_num [Nat.factorial] at this ⊢
  have h2 : (2 : ℝ) ^ ((1 : ℝ) - 3) = 1 / 4 := by
    rw [show (1 : ℝ) - 3 = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by norm_num), rpow_natCast]
    norm_num
  rw [h4, h2] at h
  rw [show 9 / 2 * zetaSum 3 = (1 - 1 / 4) * (6 * zetaSum 3) by ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [kernel]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  ring

lemma integral_sqrt_mul_kernel : ∫ x in Ioi (0 : ℝ), x ^ (1 / 2 : ℝ) * kernel x
    = (1 - 2 ^ (-(3 / 2) : ℝ)) * (Gamma (7 / 2) * zetaSum (5 / 2)) := by
  have h := fermi_moment (s := 5 / 2) (by norm_num)
  rw [show (1 : ℝ) - 5 / 2 = -(3 / 2) by norm_num, show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0 : ℝ) < x := hx
  simp only [kernel]
  rw [← mul_assoc, ← rpow_natCast x 2, ← rpow_add hx']
  norm_num

/-- The isotropic cone: integral of the kernel over the complex plane. -/
theorem integral_kernel_norm : ∫ w : ℂ, kernel ‖w‖ = 9 * π * zetaSum 3 := by
  rw [integral_fun_norm_addHaar volume kernel, Complex.finrank_real_complex]
  have : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [this]
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul]
  rw [integral_mul_kernel]
  push_cast; ring

/-! ### The semi-Dirac integral -/

/-- Angular factor of the semi-Dirac density of states. -/
noncomputable def angular : ℝ :=
  ∫ θ in Ioo (-π) π, if 0 < cos θ then cos θ ^ (-(1 / 2) : ℝ) else 0

lemma polar_half (g : ℝ → ℝ) :
    ∫ q : ℝ × ℝ, (if 0 < q.1 then q.1 ^ (-(1 / 2) : ℝ) else 0) * g √(q.2 ^ 2 + q.1 ^ 2)
      = (∫ r in Ioi (0 : ℝ), r ^ (1 / 2 : ℝ) * g r) * angular := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target, angular,
    ← setIntegral_prod_mul]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  have hr : 0 < p.1 := hp.1
  simp only [polarCoord_symm_apply, smul_eq_mul]
  have h1 : √((p.1 * sin p.2) ^ 2 + (p.1 * cos p.2) ^ 2) = p.1 := by
    rw [show (p.1 * sin p.2) ^ 2 + (p.1 * cos p.2) ^ 2 = p.1 ^ 2 by
      nlinarith [sin_sq_add_cos_sq p.2]]
    exact sqrt_sq hr.le
  rw [h1]
  by_cases hc : 0 < cos p.2
  · rw [ite_eq_left (mul_pos hr hc), ite_eq_left hc, mul_rpow hr.le hc.le]
    have : p.1 ^ (1 / 2 : ℝ) = p.1 * p.1 ^ (-(1 / 2) : ℝ) := by
      rw [← rpow_one_add' hr.le (by norm_num)]; norm_num
    rw [this]; ring
  · rw [ite_eq_right hc, ite_eq_right (by rwa [mul_pos_iff_of_pos_left hr])]
    simp

lemma integrable_half : Integrable
    (fun v : ℝ => (if 0 < v then v ^ (-(1 / 2) : ℝ) else 0) * (1 + v ^ 2)⁻¹) := by
  have h1 : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2) : ℝ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have h2 := (h1.integrable_indicator measurableSet_Ioc).add integrable_inv_one_add_sq
  refine h2.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
  · refine (Measurable.mul ?_ ((measurable_const.add ((measurable_id (α := ℝ)).pow_const 2)).inv)).aestronglyMeasurable
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · have h3 : (0 : ℝ) < (1 + v ^ 2)⁻¹ := by positivity
    have h4 : (1 + v ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    simp only [Pi.add_apply]
    by_cases hv : 0 < v
    · have h5 : 0 < v ^ (-(1 / 2) : ℝ) := by positivity
      rw [ite_eq_left hv, Real.norm_of_nonneg (by positivity)]
      by_cases hv1 : v ≤ 1
      · rw [indicator_of_mem (show v ∈ Ioc (0 : ℝ) 1 from ⟨hv, hv1⟩)]
        nlinarith
      · rw [indicator_of_notMem (fun h : v ∈ Ioc (0 : ℝ) 1 => hv1 h.2)]
        have : v ^ (-(1 / 2) : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        nlinarith
    · rw [ite_eq_right hv, zero_mul, norm_zero]
      refine add_nonneg (indicator_nonneg (fun x hx => ?_) _) h3.le
      exact rpow_nonneg hx.1.le _

lemma four_bound {a b r : ℝ} (hr : √(a ^ 2 + b ^ 2) = r) :
    ((1 + r) ^ 4)⁻¹ ≤ (1 + a ^ 2)⁻¹ * (1 + b ^ 2)⁻¹ := by
  have h0 : 0 ≤ r := hr ▸ sqrt_nonneg _
  have h1 : r ^ 2 = a ^ 2 + b ^ 2 := by rw [← hr]; exact sq_sqrt (by positivity)
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have ha : 1 + a ^ 2 ≤ (1 + r) ^ 2 := by nlinarith [sq_nonneg b]
  have hb : 1 + b ^ 2 ≤ (1 + r) ^ 2 := by nlinarith [sq_nonneg a]
  calc (1 + a ^ 2) * (1 + b ^ 2) ≤ (1 + r) ^ 2 * (1 + r) ^ 2 := by gcongr
    _ = (1 + r) ^ 4 := by ring

lemma integrable_semi : Integrable fun q : ℝ × ℝ => (1 + q.1 ^ 2)⁻¹ * (1 + (q.2 ^ 2) ^ 2)⁻¹ := by
  refine Integrable.mul_prod (f := fun u : ℝ => (1 + u ^ 2)⁻¹)
    (g := fun p : ℝ => (1 + (p ^ 2) ^ 2)⁻¹) integrable_inv_one_add_sq ?_
  refine (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (p ^ 2 - 1), sq_nonneg p]

lemma semi_polar {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ r, 0 ≤ r → |g r| ≤ M * ((1 + r) ^ 4)⁻¹) :
    ∫ q : ℝ × ℝ, g √(q.1 ^ 2 + (q.2 ^ 2) ^ 2)
      = (∫ r in Ioi (0 : ℝ), r ^ (1 / 2 : ℝ) * g r) * angular := by
  have hM0 : 0 ≤ M := by
    have := hM 0 le_rfl
    simp at this
    exact (abs_nonneg _).trans this
  have hb : ∀ a b : ℝ, |g √(a ^ 2 + b ^ 2)| ≤ M * ((1 + a ^ 2)⁻¹ * (1 + b ^ 2)⁻¹) := fun a b =>
    (hM _ (sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left (four_bound rfl) hM0)
  have hi1 : Integrable fun q : ℝ × ℝ => g √(q.1 ^ 2 + (q.2 ^ 2) ^ 2) := by
    refine (integrable_semi.const_mul M).mono'
      (hg.comp (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    exact hb _ _
  have hi2 : Integrable fun q : ℝ × ℝ =>
      (if 0 < q.1 then q.1 ^ (-(1 / 2) : ℝ) else 0) * g √(q.2 ^ 2 + q.1 ^ 2) := by
    refine ((integrable_half.mul_prod integrable_inv_one_add_sq).const_mul M).mono' ?_
      (Filter.Eventually.of_forall fun q => ?_)
    · refine (Measurable.mul ?_ (hg.comp (by fun_prop)).measurable).aestronglyMeasurable
      exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop)
        measurable_const
    · have h0 : 0 ≤ (if 0 < q.1 then q.1 ^ (-(1 / 2) : ℝ) else 0) := by
        split_ifs with h
        · positivity
        · exact le_rfl
      rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hb q.2 q.1) h0).trans (le_of_eq ?_)
      ring
  rw [← polar_half, Measure.volume_eq_prod, integral_prod _ hi1, integral_prod_symm _ hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  have h1 := integral_comp_abs (f := fun p => g √(u ^ 2 + (p ^ 2) ^ 2))
  simp only [sq_abs] at h1
  have h2 := integral_comp_rpow_Ioi_of_pos
    (g := fun v => v ^ (-(1 / 2) : ℝ) * g √(u ^ 2 + v ^ 2)) (two_pos : (0 : ℝ) < 2)
  rw [h1, ← integral_const_mul]
  have h3 : ∫ v : ℝ, (if 0 < v then v ^ (-(1 / 2) : ℝ) else 0) * g √(u ^ 2 + v ^ 2)
      = ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2) : ℝ) * g √(u ^ 2 + v ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : 0 < v
    · simp [indicator, hv]
    · simp [indicator, hv]
  rw [h3, ← h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
  have hp' : (0 : ℝ) < p := hp
  simp only [smul_eq_mul, rpow_two]
  have h4 : (p ^ 2) ^ (-(1 / 2) : ℝ) = p⁻¹ := by
    rw [← rpow_natCast p 2, ← rpow_mul hp'.le]
    norm_num
    exact rpow_neg_one p
  rw [h4]
  norm_num
  field_simp

/-- The angular factor, found by evaluating a Gaussian-type integral in two ways. -/
theorem angular_eq : angular = √π * Gamma (1 / 4) / Gamma (3 / 4) := by
  have h := semi_polar (g := fun r => exp (-r ^ 2)) (by fun_prop) (M := 3000) (fun r hr => by
    rw [abs_of_nonneg (exp_pos _).le]
    have h1 := pow_div_factorial_le_exp (x := r ^ 2) (by positivity) 2
    have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h2, div_le_iff₀ (by norm_num)] at h1
    have h3 : 1 ≤ exp (r ^ 2) := one_le_exp (by positivity)
    rw [exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
    have h4 : (1 + r) ^ 4 ≤ 8 * (1 + (r ^ 2) ^ 2) := by
      have : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
      calc (1 + r) ^ 4 = ((1 + r) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (1 + r ^ 2)) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (r ^ 2 - 1)]
    nlinarith)
  have hr : ∫ r in Ioi (0 : ℝ), r ^ (1 / 2 : ℝ) * exp (-r ^ 2) = 1 / 2 * Gamma (3 / 4) := by
    have := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 1 / 2) (by norm_num) (by norm_num)
    simp only [rpow_two] at this
    rw [this]; norm_num
  have hq : ∫ p : ℝ, exp (-(p ^ 2) ^ 2) = 1 / 2 * Gamma (1 / 4) := by
    have h1 := integral_comp_abs (f := fun p => exp (-(p ^ 2) ^ 2))
    simp only [sq_abs] at h1
    have h2 := integral_rpow_mul_exp_neg_rpow (p := 4) (q := 0) (by norm_num) (by norm_num)
    rw [h1]
    have h3 : ∫ p in Ioi (0 : ℝ), exp (-(p ^ 2) ^ 2) = 1 / 4 * Gamma (1 / 4) := by
      have e : (0 + 1 : ℝ) / 4 = 1 / 4 := by norm_num
      rw [e] at h2
      rw [← h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun p _ => ?_
      simp only [rpow_zero, one_mul]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
      congr 1; ring
    rw [h3]; ring
  have hl : ∫ q : ℝ × ℝ, exp (-√(q.1 ^ 2 + (q.2 ^ 2) ^ 2) ^ 2) = √π * (1 / 2 * Gamma (1 / 4)) := by
    have hg := integral_gaussian 1
    simp only [neg_mul, one_mul, div_one] at hg
    rw [← hq, ← hg, Measure.volume_eq_prod, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only
    rw [sq_sqrt (by positivity), ← exp_add]
    congr 1; ring
  rw [hl, hr] at h
  have hG : 0 < Gamma (3 / 4) := Gamma_pos_of_pos (by norm_num)
  field_simp
  linarith

/-- The semi-Dirac dispersion: integral of the kernel over the plane. -/
theorem integral_kernel_semi : ∫ q : ℝ × ℝ, kernel √(q.1 ^ 2 + (q.2 ^ 2) ^ 2)
    = (1 - 2 ^ (-(3 / 2) : ℝ)) * (Gamma (7 / 2) * zetaSum (5 / 2))
      * (√π * Gamma (1 / 4) / Gamma (3 / 4)) := by
  rw [semi_polar continuous_kernel (M := 3000)
    (fun r hr => by rw [abs_of_nonneg (kernel_nonneg r)]; exact kernel_le_pow hr),
    integral_sqrt_mul_kernel, angular_eq]

end GrapheneLowTemp
