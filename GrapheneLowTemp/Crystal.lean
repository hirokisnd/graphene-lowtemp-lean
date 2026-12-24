import GrapheneLowTemp.Riemann

/-!
# From a finite crystal to the momentum integral

The Hamiltonian of an `N × N` crystal with periodic boundary conditions is written as a matrix on
its `2 N²` atoms. Its eigenvalues are found exactly, and the specific heat per unit cell converges
to `specificHeat` as `N → ∞`.
-/

open Real Set Filter Topology

namespace GrapheneLowTemp

/-- Unit cells of the `N × N` crystal with periodic boundary conditions. -/
abbrev Cells (N : ℕ) := ZMod N × ZMod N

/-- Amplitude for hopping between the first atom of cell `r` and the second atom of cell `s`. -/
def hop (t₁ t₂ t₃ : ℝ) (N : ℕ) (r s : Cells N) : ℝ :=
  (if s = r + (1, 0) then t₁ else 0) + (if s = r + (0, 1) then t₂ else 0)
    + (if s = r then t₃ else 0)

/-- Hamiltonian of the finite crystal. An atom is a pair (sublattice, unit cell). -/
def crystalHamiltonian (t₁ t₂ t₃ : ℝ) (N : ℕ) : Matrix (Fin 2 × Cells N) (Fin 2 × Cells N) ℂ :=
  fun x y => (!![0, (hop t₁ t₂ t₃ N x.2 y.2 : ℂ); (hop t₁ t₂ t₃ N y.2 x.2 : ℂ), 0] :
    Matrix (Fin 2) (Fin 2) ℂ) x.1 y.1

lemma crystalHamiltonian_isHermitian (t₁ t₂ t₃ : ℝ) (N : ℕ) :
    (crystalHamiltonian t₁ t₂ t₃ N).IsHermitian := by
  ext ⟨a, r⟩ ⟨b, s⟩
  fin_cases a <;> fin_cases b <;> simp [crystalHamiltonian, Matrix.conjTranspose_apply]

/-- Electronic energy per unit cell of the finite crystal at zero chemical potential: every
eigenvalue `E`, for both spins, is occupied with probability `fermi (E / T)`. -/
noncomputable def crystalEnergy (t₁ t₂ t₃ : ℝ) (N : ℕ) [NeZero N] (T : ℝ) : ℝ :=
  2 / (N : ℝ) ^ 2 * ∑ x, (crystalHamiltonian_isHermitian t₁ t₂ t₃ N).eigenvalues x
    * fermi ((crystalHamiltonian_isHermitian t₁ t₂ t₃ N).eigenvalues x / T)

/-- Specific heat per unit cell of the finite crystal. -/
noncomputable def crystalSpecificHeat (t₁ t₂ t₃ : ℝ) (N : ℕ) [NeZero N] (T : ℝ) : ℝ :=
  deriv (crystalEnergy t₁ t₂ t₃ N) T

section Diagonalisation

variable (t₁ t₂ t₃ : ℝ) (N : ℕ) [NeZero N]

/-- The allowed momenta. -/
noncomputable def momentum (k : Cells N) : ℝ × ℝ :=
  (2 * π * k.1.val / N, 2 * π * k.2.val / N)

/-- Plane waves. -/
noncomputable def wave (k r : Cells N) : ℂ := ZMod.stdAddChar (k.1 * r.1 + k.2 * r.2)

variable {N}

lemma stdAddChar_eq (j : ZMod N) :
    (ZMod.stdAddChar j : ℂ) = Complex.exp ((2 * π * j.val / N : ℝ) * Complex.I) := by
  have h := ZMod.stdAddChar_coe (N := N) (j.val : ℤ)
  have h2 : (((j.val : ℤ)) : ZMod N) = j := by simp
  rw [h2] at h
  rw [h]
  congr 1
  push_cast
  ring

lemma wave_add (k r s : Cells N) : wave N k (r + s) = wave N k r * wave N k s := by
  simp only [wave, ← AddChar.map_add_eq_mul, Prod.fst_add, Prod.snd_add]
  congr 1; ring

lemma wave_neg (k r : Cells N) : wave N k (-r) = star (wave N k r) := by
  have h : wave N k (-r) = ZMod.stdAddChar (-(k.1 * r.1 + k.2 * r.2)) := by
    simp only [wave, Prod.fst_neg, Prod.snd_neg]; congr 1; ring
  rw [h, wave, AddChar.map_neg_eq_conj]; rfl

lemma wave_e₁ (k : Cells N) :
    wave N k (1, 0) = Complex.exp ((momentum N k).1 * Complex.I) := by
  simp only [wave, mul_one, mul_zero, add_zero]; exact stdAddChar_eq _

lemma wave_e₂ (k : Cells N) :
    wave N k (0, 1) = Complex.exp ((momentum N k).2 * Complex.I) := by
  simp only [wave, mul_one, mul_zero, zero_add]; exact stdAddChar_eq _

lemma sum_hop_right (k r : Cells N) : ∑ s, (hop t₁ t₂ t₃ N r s : ℂ) * wave N k s
    = wave N k r * blochSum t₁ t₂ t₃ (momentum N k) := by
  simp only [hop, Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [wave_add, wave_add, wave_e₁, wave_e₂, blochSum]; ring

lemma sum_hop_left (k r : Cells N) : ∑ s, (hop t₁ t₂ t₃ N s r : ℂ) * wave N k s
    = wave N k r * star (blochSum t₁ t₂ t₃ (momentum N k)) := by
  have e : ∀ a s : Cells N, (r = s + a) = (s = r + -a) := fun a s => by
    rw [eq_iff_iff, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  have e0 : ∀ s : Cells N, (r = s) = (s = r) := fun s => by rw [eq_iff_iff, eq_comm]
  simp only [hop, Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, e, e0, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [wave_add, wave_add, wave_neg, wave_neg, wave_e₁, wave_e₂, blochSum]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- The matrix whose columns are plane waves on each sublattice. -/
noncomputable def fourier (N : ℕ) [NeZero N] : Matrix (Fin 2 × Cells N) (Fin 2 × Cells N) ℂ :=
  fun x y => if x.1 = y.1 then wave N y.2 x.2 else 0

/-- Its inverse. -/
noncomputable def fourierInv (N : ℕ) [NeZero N] : Matrix (Fin 2 × Cells N) (Fin 2 × Cells N) ℂ :=
  fun x y => if x.1 = y.1 then star (wave N x.2 y.2) / (N : ℂ) ^ 2 else 0

lemma sum_wave (k l : Cells N) :
    ∑ r, star (wave N k r) * wave N l r = if k = l then (N : ℂ) ^ 2 else 0 := by
  have h1 : ∀ r : Cells N, star (wave N k r) * wave N l r
      = ZMod.stdAddChar (r.1 * (l.1 - k.1)) * ZMod.stdAddChar (r.2 * (l.2 - k.2)) := by
    intro r
    rw [← wave_neg]
    simp only [wave, ← AddChar.map_add_eq_mul, Prod.fst_neg, Prod.snd_neg]
    congr 1; ring
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  by_cases hk : k = l
  · subst hk; simp [sq]
  · have : l.1 - k.1 ≠ 0 ∨ l.2 - k.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hk (Prod.ext (sub_eq_zero.1 hc.1).symm (sub_eq_zero.1 hc.2).symm)
    rcases this with h | h <;> simp [h, hk]

lemma fourierInv_mul : fourierInv N * fourier N = 1 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have key : ∀ k l : Cells N, (∑ r : Cells N, star (wave N k r) / (N : ℂ) ^ 2 * wave N l r)
      = if k = l then 1 else 0 := by
    intro k l
    simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div, sum_wave]
    split_ifs
    · exact div_self (pow_ne_zero 2 hN)
    · exact zero_div _
  ext ⟨a, k⟩ ⟨b, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  fin_cases a <;> fin_cases b
  · simpa [fourierInv, fourier] using key k l
  · simp [fourierInv, fourier]
  · simp [fourierInv, fourier]
  · simpa [fourierInv, fourier] using key k l

/-- Plane waves turn the crystal Hamiltonian into one `2 × 2` Bloch block per momentum. -/
lemma hamiltonian_mul_fourier : crystalHamiltonian t₁ t₂ t₃ N * fourier N
    = fourier N * Matrix.blockDiagonal fun k => blochHamiltonian t₁ t₂ t₃ (momentum N k) := by
  ext ⟨a, r⟩ ⟨b, k⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [fourier, Matrix.blockDiagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  have hR : ∀ c : Fin 2, (∑ l : Cells N, if l = k then if a = c then
      wave N l r * blochHamiltonian t₁ t₂ t₃ (momentum N l) c b else 0 else 0)
      = if a = c then wave N k r * blochHamiltonian t₁ t₂ t₃ (momentum N k) c b else 0 := by
    intro c; rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)]
  simp only [hR]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a)]
  have hL : ∀ c : Fin 2, (∑ s : Cells N, if c = b then
      crystalHamiltonian t₁ t₂ t₃ N (a, r) (c, s) * wave N k s else 0)
      = if c = b then ∑ s : Cells N, crystalHamiltonian t₁ t₂ t₃ N (a, r) (c, s) * wave N k s
        else 0 := by
    intro c; split_ifs <;> simp
  simp only [hL]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ b)]
  fin_cases a <;> fin_cases b
  · simp [crystalHamiltonian, blochHamiltonian]
  · simpa [crystalHamiltonian, blochHamiltonian] using sum_hop_right t₁ t₂ t₃ k r
  · simpa [crystalHamiltonian, blochHamiltonian] using sum_hop_left t₁ t₂ t₃ k r
  · simp [crystalHamiltonian, blochHamiltonian]

lemma charpoly_blockDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  have h : (Matrix.blockDiagonal M).charmatrix = Matrix.blockDiagonal fun k => (M k).charmatrix := by
    ext1 ⟨a, k⟩ ⟨b, l⟩
    by_cases hk : k = l <;> by_cases ha : a = b <;>
      simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hk, ha]
  rw [Matrix.charpoly, h, Matrix.det_blockDiagonal]; rfl

/-- **Exact spectrum of the finite crystal**: `±ε(k)` over the `N²` allowed momenta. -/
theorem crystalHamiltonian_charpoly : (crystalHamiltonian t₁ t₂ t₃ N).charpoly
    = ∏ k : Cells N, (Polynomial.X - Polynomial.C (bandEnergy t₁ t₂ t₃ (momentum N k) : ℂ))
        * (Polynomial.X - Polynomial.C (-bandEnergy t₁ t₂ t₃ (momentum N k) : ℂ)) := by
  have h1 : crystalHamiltonian t₁ t₂ t₃ N = fourier N
      * ((Matrix.blockDiagonal fun k => blochHamiltonian t₁ t₂ t₃ (momentum N k))
        * fourierInv N) := by
    rw [← Matrix.mul_assoc, ← hamiltonian_mul_fourier, Matrix.mul_assoc,
      mul_eq_one_comm.1 (fourierInv_mul (N := N)), Matrix.mul_one]
  rw [h1, Matrix.charpoly_mul_comm, Matrix.mul_assoc, fourierInv_mul, Matrix.mul_one,
    charpoly_blockDiagonal]
  simp only [blochHamiltonian_charpoly]

lemma sum_eigenvalues (g : ℝ → ℝ) :
    ∑ x, g ((crystalHamiltonian_isHermitian t₁ t₂ t₃ N).eigenvalues x)
      = ∑ k : Cells N, (g (bandEnergy t₁ t₂ t₃ (momentum N k))
        + g (-bandEnergy t₁ t₂ t₃ (momentum N k))) := by
  have h1 := (crystalHamiltonian_isHermitian t₁ t₂ t₃ N).roots_charpoly_eq_eigenvalues
  rw [crystalHamiltonian_charpoly, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun k _ =>
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))] at h1
  have h2 := congrArg (fun m : Multiset ℂ => (m.map fun z => g z.re).sum) h1
  simp only [Multiset.map_map, Multiset.map_bind, Multiset.sum_bind] at h2
  have h3 : ∀ k : Cells N, (Multiset.map (fun z : ℂ => g z.re)
      ((Polynomial.X - Polynomial.C (bandEnergy t₁ t₂ t₃ (momentum N k) : ℂ))
        * (Polynomial.X - Polynomial.C (-bandEnergy t₁ t₂ t₃ (momentum N k) : ℂ))).roots).sum
      = g (bandEnergy t₁ t₂ t₃ (momentum N k)) + g (-bandEnergy t₁ t₂ t₃ (momentum N k)) := by
    intro k
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp
  simp only [h3] at h2
  exact h2.symm

lemma sum_cells (F : ℝ × ℝ → ℝ) : ∑ k : Cells N, F (momentum N k)
    = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F (2 * π * i / N, 2 * π * j / N) := by
  have h : ∀ G : ℕ → ℝ, ∑ k : ZMod N, G k.val = ∑ i ∈ Finset.range N, G i := fun G =>
    Finset.sum_nbij' (fun k : ZMod N => k.val) (fun i : ℕ => (i : ZMod N))
      (fun k _ => Finset.mem_range.2 (ZMod.val_lt k)) (fun _ _ => Finset.mem_univ _)
      (fun k _ => ZMod.natCast_zmod_val k)
      (fun i hi => ZMod.val_cast_of_lt (Finset.mem_range.1 hi)) (fun _ _ => rfl)
  rw [Fintype.sum_prod_type]
  simp only [momentum]
  rw [h (fun i => ∑ l : ZMod N, F (2 * π * i / N, 2 * π * l.val / N))]
  exact Finset.sum_congr rfl fun i _ => h (fun j => F (2 * π * i / N, 2 * π * j / N))

lemma crystalEnergy_eq (T : ℝ) : crystalEnergy t₁ t₂ t₃ N T
    = 2 / (N : ℝ) ^ 2 * ∑ k : Cells N,
      (bandEnergy t₁ t₂ t₃ (momentum N k) * fermi (bandEnergy t₁ t₂ t₃ (momentum N k) / T)
      + (-bandEnergy t₁ t₂ t₃ (momentum N k))
        * fermi (-bandEnergy t₁ t₂ t₃ (momentum N k) / T)) := by
  rw [crystalEnergy, sum_eigenvalues t₁ t₂ t₃ (fun E => E * fermi (E / T))]

lemma crystalSpecificHeat_eq {T : ℝ} (hT : 0 < T) : crystalSpecificHeat t₁ t₂ t₃ N T
    = 2 / (N : ℝ) ^ 2 * ∑ k : Cells N, 2 * kernel (bandEnergy t₁ t₂ t₃ (momentum N k) / T) := by
  have h : HasDerivAt (crystalEnergy t₁ t₂ t₃ N) (2 / (N : ℝ) ^ 2 * ∑ k : Cells N,
      2 * kernel (bandEnergy t₁ t₂ t₃ (momentum N k) / T)) T := by
    have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun (k : Cells N) _ =>
      hasDerivAt_level (bandEnergy t₁ t₂ t₃ (momentum N k)) hT).const_mul (2 / (N : ℝ) ^ 2)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun T => ?_)
    exact crystalEnergy_eq t₁ t₂ t₃ T
  exact h.deriv

end Diagonalisation

/-- **Thermodynamic limit of the energy**: the energy per unit cell of the finite crystal, computed
from the eigenvalues of its Hamiltonian, converges to `energyPerCell`. -/
theorem crystalEnergy_tendsto (t₁ t₂ t₃ T : ℝ) :
    Tendsto (fun n : ℕ => crystalEnergy t₁ t₂ t₃ (n + 1) T) atTop
      (𝓝 (energyPerCell t₁ t₂ t₃ T)) := by
  have hc := continuous_bandEnergy t₁ t₂ t₃
  have h := ((grid_average (h := fun k => bandEnergy t₁ t₂ t₃ k * fermi (bandEnergy t₁ t₂ t₃ k / T)
      + (-bandEnergy t₁ t₂ t₃ k) * fermi (-bandEnergy t₁ t₂ t₃ k / T))
    ((hc.mul (continuous_fermi.comp (hc.div_const T))).add
      (hc.neg.mul (continuous_fermi.comp (hc.neg.div_const T))))
    (fun x y => by simp only [bandEnergy_period₁])
    (fun x y => by simp only [bandEnergy_period₂])).comp (tendsto_add_atTop_nat 1)).const_mul 2
  rw [energyPerCell, mul_assoc]
  refine h.congr fun n => ?_
  rw [crystalEnergy_eq, sum_cells (N := n + 1) (fun k =>
    bandEnergy t₁ t₂ t₃ k * fermi (bandEnergy t₁ t₂ t₃ k / T)
      + (-bandEnergy t₁ t₂ t₃ k) * fermi (-bandEnergy t₁ t₂ t₃ k / T))]
  simp only [Function.comp]
  ring

/-- **Thermodynamic limit of the specific heat.** This justifies `specificHeat`: it is the limit,
as `N → ∞`, of the specific heat per unit cell of an actual `N × N` crystal. -/
theorem crystalSpecificHeat_tendsto (t₁ t₂ t₃ : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => crystalSpecificHeat t₁ t₂ t₃ (n + 1) T) atTop
      (𝓝 (specificHeat t₁ t₂ t₃ T)) := by
  have h := ((grid_average (h := fun k => kernel (bandEnergy t₁ t₂ t₃ k / T))
    (continuous_kernel.comp ((continuous_bandEnergy t₁ t₂ t₃).div_const T))
    (fun x y => by simp only [bandEnergy_period₁])
    (fun x y => by simp only [bandEnergy_period₂])).comp (tendsto_add_atTop_nat 1)).const_mul 4
  have e : 4 * (((2 * π) ^ 2)⁻¹ * ∫ k in cell, kernel (bandEnergy t₁ t₂ t₃ k / T))
      = specificHeat t₁ t₂ t₃ T := by
    rw [specificHeat_eq _ _ _ hT]
    have := pi_pos
    field_simp
    ring
  rw [e] at h
  refine h.congr fun n => ?_
  rw [crystalSpecificHeat_eq _ _ _ hT, ← Finset.mul_sum,
    sum_cells (N := n + 1) (fun k => kernel (bandEnergy t₁ t₂ t₃ k / T))]
  simp only [Function.comp]
  ring

end GrapheneLowTemp
