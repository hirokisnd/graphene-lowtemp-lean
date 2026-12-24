import GrapheneLowTemp.Merging
import GrapheneLowTemp.Gapped

/-! # Unstrained graphene, and which hoppings minimise the `T²` coefficient -/

open Real Filter Topology

namespace GrapheneLowTemp

lemma triangleArea_equilateral {t : ℝ} (ht : 0 < t) :
    triangleArea t t t = √3 / 4 * t ^ 2 := by
  have h : (t + t + t) * (-t + t + t) * (t - t + t) * (t + t - t) = 3 * (t ^ 2) ^ 2 := by ring
  rw [triangleArea, h, sqrt_mul (by norm_num), sqrt_sq (by positivity)]
  ring

/-- **Unstrained graphene**: `C(T) / T² → 12 √3 ζ(3) / (π t²)` per unit cell of two atoms, that is
`6 √3 ζ(3) / (π t²)` per atom. -/
theorem specificHeat_graphene {t : ℝ} (ht : 0 < t) :
    Tendsto (fun T => specificHeat t t t T / T ^ 2) (𝓝[>] 0)
      (𝓝 (12 * √3 * zetaSum 3 / (π * t ^ 2))) := by
  have h := specificHeat_semimetal ht ht ht (by linarith) (by linarith) (by linarith)
  have e : 9 * zetaSum 3 / (π * triangleArea t t t) = 12 * √3 * zetaSum 3 / (π * t ^ 2) := by
    rw [triangleArea_equilateral ht]
    have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
    have h4 : 0 < √3 := by positivity
    have := pi_pos
    field_simp
    rw [sq, h3]; ring
  rwa [e] at h

/-- **Merging point with two equal weak bonds** `(t, t, 2t)`: per unit cell,
`C(T) / T^{3/2} → 15 (4 - √2) ζ(5/2) Γ(1/4) / (32 π Γ(3/4) t^{3/2})`. -/
theorem specificHeat_merging_equal {t : ℝ} (ht : 0 < t) :
    Tendsto (fun T => specificHeat t t (2 * t) T / T ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (15 * (4 - √2) * zetaSum (5 / 2) * Gamma (1 / 4)
        / (32 * π * Gamma (3 / 4) * t ^ (3 / 2 : ℝ)))) := by
  have h := specificHeat_merging ht ht
  have hG : 0 < Gamma (3 / 4) := Gamma_pos_of_pos (by norm_num)
  have hpi := pi_pos
  have g1 : Gamma (7 / 2) = 15 / 8 * √π := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have g2 : (2 : ℝ) ^ (-(3 / 2) : ℝ) = √2 / 4 := by
    rw [show (-(3 / 2) : ℝ) = 1 / 2 - (2 : ℕ) by norm_num, rpow_sub (by norm_num), rpow_natCast,
      ← sqrt_eq_rpow]
    norm_num
  have g3 : √(t * t * (t + t) / 2) = t ^ (3 / 2 : ℝ) := by
    rw [show t * t * (t + t) / 2 = t ^ 3 by ring, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht.le]
    norm_num
  have e : (1 - 2 ^ (-(3 / 2) : ℝ)) * Gamma (7 / 2) * zetaSum (5 / 2)
        * (√π * Gamma (1 / 4) / Gamma (3 / 4)) / (π ^ 2 * √(t * t * (t + t) / 2))
      = 15 * (4 - √2) * zetaSum (5 / 2) * Gamma (1 / 4)
        / (32 * π * Gamma (3 / 4) * t ^ (3 / 2 : ℝ)) := by
    rw [g1, g2, g3]
    have h1 : 0 < t ^ (3 / 2 : ℝ) := by positivity
    have h2 : √π ^ 2 = π := sq_sqrt hpi.le
    field_simp
    rw [h2]
    ring
  rwa [e, ← two_mul] at h

/-- Weitzenböck's inequality: among triangles with a given sum of squared sides the equilateral one
has the largest area. -/
lemma weitzenbock (a b c : ℝ) : 4 * √3 * triangleArea a b c ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have h1 : 4 * √3 * triangleArea a b c
      = √(3 * ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c))) := by
    rw [triangleArea, sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; ring
  rw [h1]
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2)]

/-- **Unstrained graphene has the smallest `T²` coefficient.** At a fixed mean square hopping
`t² = (t₁² + t₂² + t₃²) / 3`, equal hoppings minimise the coefficient found in
`specificHeat_semimetal`. -/
theorem coefficient_minimal {t₁ t₂ t₃ t : ℝ} (ht : 0 < t)
    (hS : 0 < triangleArea t₁ t₂ t₃) (hmean : t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 = 3 * t ^ 2) :
    12 * √3 * zetaSum 3 / (π * t ^ 2) ≤ 9 * zetaSum 3 / (π * triangleArea t₁ t₂ t₃) := by
  have hz : 0 < zetaSum 3 := zetaSum_pos (by norm_num)
  have hpi := pi_pos
  have h1 := weitzenbock t₁ t₂ t₃
  rw [hmean] at h1
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : 0 ≤ 3 * zetaSum 3 * π := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h5]

end GrapheneLowTemp
