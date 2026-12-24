import GrapheneLowTemp.Symmetry

/-! # Averages over a finite momentum grid converge to the momentum integral -/

open MeasureTheory Real Set Filter Topology

namespace GrapheneLowTemp

lemma riemann_one {g : ℝ → ℝ} (hg : Continuous g) {ε : ℝ} {N : ℕ} (hN : 0 < N)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| ≤ 1 / N → |g x - g y| ≤ ε) :
    |(∑ i ∈ Finset.range N, g (i / N)) / N - ∫ x in (0 : ℝ)..1, g x| ≤ ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∫ x in (0 : ℝ)..1, g x
      = ∑ i ∈ Finset.range N, ∫ x in ((i : ℕ) / N : ℝ)..((i + 1 : ℕ) / N : ℝ), g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i / N : ℝ))
      fun i _ => hg.intervalIntegrable _ _]
    simp [hN'.ne']
  have h2 : ∀ i ∈ Finset.range N,
      |g (i / N) / N - ∫ x in ((i : ℕ) / N : ℝ)..((i + 1 : ℕ) / N : ℝ), g x| ≤ ε / N := by
    intro i hi
    have hi' : ((i : ℝ) + 1) ≤ N := by exact_mod_cast Finset.mem_range.1 hi
    have e1 : ((i + 1 : ℕ) / N : ℝ) - i / N = 1 / N := by push_cast; ring
    have e2 : g (i / N) / N = ∫ _ in ((i : ℕ) / N : ℝ)..((i + 1 : ℕ) / N : ℝ), g (i / N) := by
      rw [intervalIntegral.integral_const, e1, smul_eq_mul]; ring
    have hle : (i / N : ℝ) ≤ (i + 1 : ℕ) / N := by
      have : (0 : ℝ) < 1 / N := by positivity
      linarith
    rw [e2, ← intervalIntegral.integral_sub (by simp) (hg.intervalIntegrable _ _)]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε)
      (a := (i / N : ℝ)) (b := (i + 1 : ℕ) / N) (f := fun x => g (i / N) - g x) (by
        intro x hx
        rw [uIoc_of_le hle] at hx
        have a1 : (0 : ℝ) ≤ i / N := by positivity
        have a2 : ((i + 1 : ℕ) / N : ℝ) ≤ 1 := by
          rw [div_le_one hN']; push_cast; exact hi'
        refine h _ ⟨a1, hle.trans a2⟩ _ ⟨a1.trans hx.1.le, hx.2.trans a2⟩ ?_
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1])]
        linarith [hx.2])
    rw [e1, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)] at h3
    calc _ ≤ ε * (1 / N) := h3
      _ = ε / N := by ring
  rw [h1, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

lemma riemann_two {h : ℝ × ℝ → ℝ} (hh : Continuous h) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      h (i / N, j / N)) / (N : ℝ) ^ 2) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h (x, y))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous hh.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 3) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n + 1, fun N hN => ?_⟩
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNδ : (1 : ℝ) / N < δ := by
    have : (n : ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
    rw [div_lt_iff₀ hN']
    rw [div_lt_iff₀ hδ] at hn
    nlinarith
  have m1 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Icc (0 : ℝ) 1, |y - y'| ≤ 1 / N →
      |h (x, y) - h (x, y')| ≤ ε / 3 := fun x hx y hy y' hy' hyy => by
    refine (hd (x, y) ⟨hx, hy⟩ (x, y') ⟨hx, hy'⟩ ?_).le
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt hδ (hyy.trans_lt hNδ)
  have m2 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, |x - x'| ≤ 1 / N →
      |(∫ y in (0 : ℝ)..1, h (x, y)) - ∫ y in (0 : ℝ)..1, h (x', y)| ≤ ε / 3 :=
    fun x hx x' hx' hxx => by
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => h (x, y)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y => h (x', y)).intervalIntegrable _ _)]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 3)
      (a := (0 : ℝ)) (b := 1) (f := fun y => h (x, y) - h (x', y)) (by
        intro y hy
        rw [uIoc_of_le zero_le_one] at hy
        refine (hd (x, y) ⟨hx, hy.1.le, hy.2⟩ (x', y) ⟨hx', hy.1.le, hy.2⟩ ?_).le
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_lt (hxx.trans_lt hNδ) hδ)
    simpa using h3
  have hG : Continuous fun x => ∫ y in (0 : ℝ)..1, h (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by exact hh) _ _
  have r1 := riemann_one hG hN0 m2
  have r2 : ∀ i ∈ Finset.range N, |(∑ j ∈ Finset.range N, h (i / N, j / N)) / N
      - ∫ y in (0 : ℝ)..1, h (i / N, y)| ≤ ε / 3 := fun i hi => by
    have hi' : (i : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact riemann_one (by fun_prop : Continuous fun y => h (i / N, y)) hN0
      (m1 (i / N) ⟨by positivity, (div_le_one hN').2 hi'⟩)
  have r3 : |(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, h (i / N, j / N)) / (N : ℝ) ^ 2
      - (∑ i ∈ Finset.range N, ∫ y in (0 : ℝ)..1, h (i / N, y)) / N| ≤ ε / 3 := by
    have e : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, h (i / N, j / N)) / (N : ℝ) ^ 2
        - (∑ i ∈ Finset.range N, ∫ y in (0 : ℝ)..1, h (i / N, y)) / N
        = (∑ i ∈ Finset.range N, ((∑ j ∈ Finset.range N, h (i / N, j / N)) / N
          - ∫ y in (0 : ℝ)..1, h (i / N, y))) / N := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]; field_simp
    rw [e, abs_div, abs_of_pos hN', div_le_iff₀ hN']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum r2).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [Real.dist_eq]
  have := abs_sub_le ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, h (i / N, j / N)) / (N : ℝ) ^ 2)
    ((∑ i ∈ Finset.range N, ∫ y in (0 : ℝ)..1, h (i / N, y)) / N)
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h (x, y))
  linarith

/-- For a continuous function with period `2π` in both variables, the average over the `N × N`
momentum grid converges to the average over the unit cell. -/
lemma grid_average {h : ℝ × ℝ → ℝ} (hh : Continuous h)
    (h1 : ∀ x y, h (x + 2 * π, y) = h (x, y)) (h2 : ∀ x y, h (x, y + 2 * π) = h (x, y)) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      h (2 * π * i / N, 2 * π * j / N)) / (N : ℝ) ^ 2) atTop
      (𝓝 (((2 * π) ^ 2)⁻¹ * ∫ k in cell, h k)) := by
  have hpi := pi_pos
  have per : ∀ g : ℝ → ℝ, Function.Periodic g (2 * π) →
      ∫ x in (0 : ℝ)..1, g (2 * π * x) = (2 * π)⁻¹ * ∫ x in (-π)..π, g x := by
    intro g hg
    rw [intervalIntegral.integral_comp_mul_left g (by positivity), smul_eq_mul, mul_zero, mul_one]
    have := hg.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at this
    rw [this]
  have h3 := riemann_two (h := fun k => h (2 * π * k.1, 2 * π * k.2)) (by fun_prop)
  have e : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h (2 * π * x, 2 * π * y)
      = ((2 * π) ^ 2)⁻¹ * ∫ k in cell, h k := by
    have e1 : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, h (2 * π * x, 2 * π * y)
        = (2 * π)⁻¹ * ∫ y in (-π)..π, h (2 * π * x, y) := fun x =>
      per (fun y => h (2 * π * x, y)) (fun y => h2 _ y)
    simp only [e1]
    rw [intervalIntegral.integral_const_mul, per (fun x => ∫ y in (-π)..π, h (x, y))
      (fun x => by simp only [h1]), integral_cell_iterated hh]
    rw [sq, mul_inv]; ring
  simp only at h3
  rw [e] at h3
  refine h3.congr fun N => ?_
  simp only [mul_div_assoc]

end GrapheneLowTemp
