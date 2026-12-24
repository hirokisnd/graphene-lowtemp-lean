import GrapheneLowTemp.Dirac

/-! # Periodicity in momentum, and symmetry under relabelling the three bonds -/

open MeasureTheory Real Set Filter Topology

namespace GrapheneLowTemp

lemma integral_cell_iterated {h : ℝ × ℝ → ℝ} (hh : Continuous h) :
    ∫ k in cell, h k = ∫ x in (-π)..π, ∫ y in (-π)..π, h (x, y) := by
  have hpi : -π ≤ π := by linarith [pi_pos]
  rw [cell, Measure.volume_eq_prod, setIntegral_prod _
    (hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
    intervalIntegral.integral_of_le hpi, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [intervalIntegral.integral_of_le hpi, integral_Icc_eq_integral_Ioc]

lemma integral_period_shift {g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) (d : ℝ) :
    ∫ y in (-π)..π, g (y + d) = ∫ y in (-π)..π, g y := by
  rw [intervalIntegral.integral_comp_add_right]
  have := hg.intervalIntegral_add_eq (-π + d) (-π)
  rwa [show -π + d + 2 * π = π + d by ring, show -π + 2 * π = π by ring] at this

/-- The momentum average of a periodic function does not depend on the origin. -/
lemma integral_cell_shift {h : ℝ × ℝ → ℝ} (hh : Continuous h)
    (h1 : ∀ x y, h (x + 2 * π, y) = h (x, y)) (h2 : ∀ x y, h (x, y + 2 * π) = h (x, y))
    (d : ℝ × ℝ) : ∫ k in cell, h (k + d) = ∫ k in cell, h k := by
  rw [integral_cell_iterated hh, integral_cell_iterated (h := fun k => h (k + d)) (by fun_prop)]
  have e0 : ∀ x y, h ((x, y) + d) = h (x + d.1, y + d.2) := fun x y => rfl
  simp only [e0]
  have e : ∀ x, ∫ y in (-π)..π, h (x + d.1, y + d.2) = ∫ y in (-π)..π, h (x + d.1, y) := fun x =>
    integral_period_shift (g := fun y => h (x + d.1, y)) (fun y => h2 _ y) d.2
  simp only [e]
  exact integral_period_shift (g := fun x => ∫ y in (-π)..π, h (x, y))
    (fun x => by simp only [h1]) d.1

lemma exp_period (x : ℝ) : Complex.exp (((x + 2 * π : ℝ) : ℂ) * Complex.I)
    = Complex.exp (x * Complex.I) := by
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma bandEnergy_period₁ (t₁ t₂ t₃ x y : ℝ) :
    bandEnergy t₁ t₂ t₃ (x + 2 * π, y) = bandEnergy t₁ t₂ t₃ (x, y) := by
  simp only [bandEnergy, blochSum, exp_period]

lemma bandEnergy_period₂ (t₁ t₂ t₃ x y : ℝ) :
    bandEnergy t₁ t₂ t₃ (x, y + 2 * π) = bandEnergy t₁ t₂ t₃ (x, y) := by
  simp only [bandEnergy, blochSum, exp_period]

lemma integral_cell_swap (h : ℝ × ℝ → ℝ) : ∫ k in cell, h k.swap = ∫ k in cell, h k :=
  setIntegral_prod_swap (μ := volume) (ν := volume) (Icc (-π) π) (Icc (-π) π) h

lemma bandEnergy_swap₁₂ (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) :
    bandEnergy t₁ t₂ t₃ k.swap = bandEnergy t₂ t₁ t₃ k := by
  rw [bandEnergy, bandEnergy, blochSum, blochSum, Prod.fst_swap, Prod.snd_swap,
    add_comm (_ * _) (_ * _)]

/-- Exchanging bonds 1 and 2. -/
theorem specificHeat_swap₁₂ (t₁ t₂ t₃ : ℝ) {T : ℝ} (hT : 0 < T) :
    specificHeat t₁ t₂ t₃ T = specificHeat t₂ t₁ t₃ T := by
  rw [specificHeat_eq _ _ _ hT, specificHeat_eq _ _ _ hT,
    ← integral_cell_swap (fun k => kernel (bandEnergy t₁ t₂ t₃ k / T))]
  simp only [bandEnergy_swap₁₂]

lemma bandEnergy_swap₁₃ (t₁ t₂ t₃ x y : ℝ) :
    bandEnergy t₁ t₂ t₃ (x, y) = bandEnergy t₃ t₂ t₁ (-x, y + -x) := by
  have h1 : blochSum t₁ t₂ t₃ (x, y)
      = Complex.exp (x * Complex.I) * blochSum t₃ t₂ t₁ (-x, y + -x) := by
    have e1 : Complex.exp (((-x : ℝ) : ℂ) * Complex.I) = (Complex.exp (x * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]; push_cast; ring_nf
    have e2 : Complex.exp (((y + -x : ℝ) : ℂ) * Complex.I)
        = Complex.exp (y * Complex.I) * (Complex.exp (x * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; push_cast; ring_nf
    have e3 := Complex.exp_ne_zero (x * Complex.I)
    rw [blochSum, blochSum, e1, e2]
    generalize Complex.exp (x * Complex.I) = u at *
    field_simp
    ring
  rw [bandEnergy, h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, bandEnergy]

lemma integral_symm_neg (g : ℝ → ℝ) : ∫ x in (-π)..π, g (-x) = ∫ x in (-π)..π, g x := by
  rw [intervalIntegral.integral_comp_neg, neg_neg]

/-- Exchanging bonds 1 and 3. -/
theorem specificHeat_swap₁₃ (t₁ t₂ t₃ : ℝ) {T : ℝ} (hT : 0 < T) :
    specificHeat t₁ t₂ t₃ T = specificHeat t₃ t₂ t₁ T := by
  have hc : ∀ t₁ t₂ t₃ : ℝ, Continuous fun k => kernel (bandEnergy t₁ t₂ t₃ k / T) :=
    fun t₁ t₂ t₃ => continuous_kernel.comp ((continuous_bandEnergy t₁ t₂ t₃).div_const T)
  have e1 := integral_cell_iterated (hc t₁ t₂ t₃)
  have e2 := integral_cell_iterated (hc t₃ t₂ t₁)
  rw [specificHeat_eq t₁ t₂ t₃ hT, specificHeat_eq t₃ t₂ t₁ hT, e1, e2]
  refine congrArg (fun r => (π ^ 2)⁻¹ * r) ?_
  have e3 : ∀ x, ∫ y in (-π)..π, kernel (bandEnergy t₁ t₂ t₃ (x, y) / T)
      = ∫ y in (-π)..π, kernel (bandEnergy t₃ t₂ t₁ (-x, y) / T) := fun x => by
    rw [← integral_period_shift (g := fun y => kernel (bandEnergy t₃ t₂ t₁ (-x, y) / T))
      (fun y => congrArg (fun e => kernel (e / T)) (bandEnergy_period₂ t₃ t₂ t₁ (-x) y)) (-x)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    exact congrArg (fun e => kernel (e / T)) (bandEnergy_swap₁₃ t₁ t₂ t₃ x y)
  rw [intervalIntegral.integral_congr (fun x _ => e3 x)]
  exact integral_symm_neg (fun x => ∫ y in (-π)..π, kernel (bandEnergy t₃ t₂ t₁ (x, y) / T))

end GrapheneLowTemp
