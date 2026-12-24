import Mathlib

/-!
# Electronic specific heat of the strained honeycomb lattice: definitions

Nearest-neighbour tight-binding electrons on the honeycomb lattice with three hopping amplitudes
`t₁, t₂, t₃` (all equal in unstrained graphene). Crystal momentum is written in the coordinates
`k = (k·a₁, k·a₂)`, so that one unit cell of the reciprocal lattice is the square `[-π, π]²`,
whatever the actual bond lengths and angles are. Temperatures are in units of energy (`k_B = 1`).
-/

open MeasureTheory Real

namespace GrapheneLowTemp

/-- The off-diagonal Bloch matrix element `t₁ e^{i k₁} + t₂ e^{i k₂} + t₃`. -/
noncomputable def blochSum (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) : ℂ :=
  t₁ * Complex.exp (k.1 * Complex.I) + t₂ * Complex.exp (k.2 * Complex.I) + t₃

/-- The Bloch Hamiltonian, acting on the two sublattice amplitudes. -/
noncomputable def blochHamiltonian (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, blochSum t₁ t₂ t₃ k; star (blochSum t₁ t₂ t₃ k), 0]

/-- The upper band `ε(k) ≥ 0`. The lower band is `-ε(k)`. -/
noncomputable def bandEnergy (t₁ t₂ t₃ : ℝ) (k : ℝ × ℝ) : ℝ := ‖blochSum t₁ t₂ t₃ k‖

/-- One unit cell of the reciprocal lattice. -/
noncomputable def cell : Set (ℝ × ℝ) := Set.Icc (-π) π ×ˢ Set.Icc (-π) π

/-- The Fermi function of `x = E / T` at zero chemical potential. -/
noncomputable def fermi (x : ℝ) : ℝ := 1 / (exp x + 1)

/-- Electronic energy per unit cell at temperature `T` and zero chemical potential (half filling):
the sum over two spins and the two bands `±ε(k)` of energy times occupation, averaged over `k`. -/
noncomputable def energyPerCell (t₁ t₂ t₃ T : ℝ) : ℝ :=
  2 * ((2 * π) ^ 2)⁻¹ * ∫ k in cell,
    (bandEnergy t₁ t₂ t₃ k * fermi (bandEnergy t₁ t₂ t₃ k / T)
      + (-bandEnergy t₁ t₂ t₃ k) * fermi (-bandEnergy t₁ t₂ t₃ k / T))

/-- Electronic specific heat per unit cell (two atoms, both spins), in units of `k_B`. -/
noncomputable def specificHeat (t₁ t₂ t₃ T : ℝ) : ℝ := deriv (energyPerCell t₁ t₂ t₃) T

/-- `ζ(s) = ∑ 1 / nˢ` as a real series. See `zetaSum_eq_riemannZeta`. -/
noncomputable def zetaSum (s : ℝ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s

/-- Area of the triangle with sides `a, b, c` (Heron's formula). -/
noncomputable def triangleArea (a b c : ℝ) : ℝ :=
  √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) / 4

end GrapheneLowTemp
