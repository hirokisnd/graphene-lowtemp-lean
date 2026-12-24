import GrapheneLowTemp.Defs

/-!
# A limit on patterned graphene: a wide gap costs light carriers

`Pattern ι` describes any periodic structure cut out of the honeycomb lattice with `ι` atoms per
repeat unit: holes, ribbons and superlattices, with arbitrary on-site energies and with bonds that
may be weakened but not strengthened. Lengths are in units of the bond length.
-/

open Real Filter Topology

namespace GrapheneLowTemp

/-- The three bond vectors, as components along `u`: `u · δ_d`. -/
noncomputable def bondDot (u : ℝ × ℝ) : Fin 3 → ℝ :=
  ![u.1 / 2 + √3 / 2 * u.2, u.1 / 2 - √3 / 2 * u.2, -u.1]

/-- A periodic structure on the honeycomb lattice with atoms `ι` in the repeat unit and hoppings of
size at most `t`. Atom `i` has at most one neighbour in each of the three bond directions `d`, called
`partner d i`; where the neighbour is missing, `amp d i = 0`. `side` is `1` on one sublattice and
`-1` on the other. -/
structure Pattern (ι : Type*) (t : ℝ) where
  side : ι → ℝ
  onsite : ι → ℝ
  partner : Fin 3 → ι → ι
  amp : Fin 3 → ι → ℂ
  partner_invol : ∀ d i, partner d (partner d i) = i
  amp_le : ∀ d i, ‖amp d i‖ ≤ t
  amp_symm : ∀ d i, amp d (partner d i) = star (amp d i)
  side_partner : ∀ d i, amp d i ≠ 0 → side (partner d i) = -side i
  side_abs : ∀ i, |side i| = 1

namespace Pattern

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ} (P : Pattern ι t)

/-- The phase factor of the bond from `i` in direction `d` at momentum `k`. -/
noncomputable def phase (k : ℝ × ℝ) (d : Fin 3) (i : ι) : ℂ :=
  Complex.exp ((P.side i * bondDot k d : ℝ) * Complex.I)

/-- The Bloch Hamiltonian at momentum `k`. -/
noncomputable def hamiltonian (k : ℝ × ℝ) : Matrix ι ι ℂ := fun i j =>
  (if i = j then (P.onsite i : ℂ) else 0)
    + ∑ d, if P.partner d i = j then P.amp d i * P.phase k d i else 0

omit [Fintype ι] in
lemma hamiltonian_isHermitian (k : ℝ × ℝ) : (P.hamiltonian k).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, hamiltonian, hamiltonian, star_add, star_sum]
  congr 1
  · by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
  · refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : P.partner d i = j
    · have h' : P.partner d j = i := by rw [← h, P.partner_invol]
      rw [ite_eq_left h, ite_eq_left h', star_mul']
      by_cases h0 : P.amp d i = 0
      · have : P.amp d j = 0 := by rw [← h, P.amp_symm, h0, star_zero]
        rw [h0, this]; simp
      · have hs := P.side_partner d i h0
        rw [h] at hs
        have ha := P.amp_symm d i
        rw [h] at ha
        rw [ha, star_star, phase, phase, hs]
        congr 1
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp
    · have h' : P.partner d j ≠ i := fun e => h (by rw [← e, P.partner_invol])
      rw [ite_eq_right h, ite_eq_right h', star_zero]

/-- Distance from zero energy to the nearest level at momentum `k`: the smallest `|E|` among the
eigenvalues. When the spectrum is symmetric about zero (as it is without on-site energies), a
minimum `E₀` of this function is the band edge and the gap is `2 E₀`. -/
noncomputable def edge [Nonempty ι] (k : ℝ × ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => |(P.hamiltonian_isHermitian k).eigenvalues i|

/-- The Hamiltonian as a map of state vectors. -/
noncomputable def act (k : ℝ × ℝ) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 ((P.hamiltonian k).mulVec x.ofLp)

lemma act_apply (k : ℝ × ℝ) (x : EuclideanSpace ℂ ι) (i : ι) :
    P.act k x i = P.onsite i * x i + ∑ d, P.amp d i * P.phase k d i * x (P.partner d i) := by
  simp only [act, Matrix.mulVec, dotProduct, hamiltonian, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp

/-- Without on-site energies the levels come in pairs `±E`: flipping the sign of a state on one
sublattice reverses its energy. So a gap that reaches `E₀` above zero also reaches `E₀` below. -/
theorem act_flip (h0 : ∀ i, P.onsite i = 0) {k : ℝ × ℝ} {x : EuclideanSpace ℂ ι} {E : ℝ}
    (hx : P.act k x = (E : ℂ) • x) :
    P.act k (WithLp.toLp 2 fun i => (P.side i : ℂ) * x i)
      = ((-E : ℝ) : ℂ) • (WithLp.toLp 2 fun i => (P.side i : ℂ) * x i : EuclideanSpace ℂ ι) := by
  ext i
  have h1 := congrArg (fun y : EuclideanSpace ℂ ι => y i) hx
  simp only [act_apply, h0, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_zero, zero_mul,
    zero_add] at h1 ⊢
  have h2 : ∀ d, P.amp d i * P.phase k d i * ((P.side (P.partner d i) : ℂ) * x (P.partner d i))
      = -(P.side i : ℂ) * (P.amp d i * P.phase k d i * x (P.partner d i)) := by
    intro d
    by_cases h : P.amp d i = 0
    · simp [h]
    · rw [P.side_partner d i h]; push_cast; ring
  rw [Finset.sum_congr rfl fun d _ => h2 d, ← Finset.mul_sum, h1]
  push_cast; ring

variable [Nonempty ι]

lemma edge_nonneg (k : ℝ × ℝ) : 0 ≤ P.edge k :=
  (Finset.le_inf'_iff _ _).2 fun _ _ => abs_nonneg _

/-- Some normalised state has energy exactly `± edge`. -/
lemma exists_state (k : ℝ × ℝ) : ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧ ‖P.act k x‖ = P.edge k := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
    fun i => |(P.hamiltonian_isHermitian k).eigenvalues i|
  have hH := P.hamiltonian_isHermitian k
  refine ⟨hH.eigenvectorBasis i, hH.eigenvectorBasis.orthonormal.1 i, ?_⟩
  have h : P.act k (hH.eigenvectorBasis i) = (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
    rw [act, hH.mulVec_eigenvectorBasis]
    ext j; simp
  rw [h, norm_smul, hH.eigenvectorBasis.orthonormal.1 i, mul_one, Complex.norm_real, edge, hi]
  rfl

/-- Variational bound: no state lies closer to zero energy than the edge. -/
lemma edge_le (k : ℝ × ℝ) (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) : P.edge k ≤ ‖P.act k x‖ := by
  have hH := P.hamiltonian_isHermitian k
  set b := hH.eigenvectorBasis with hb
  have hin : ∀ i, inner ℂ (b i) (P.act k x) = (hH.eigenvalues i : ℂ) * inner ℂ (b i) x := by
    intro i
    have h1 : P.act k (b i) = (hH.eigenvalues i : ℂ) • b i := by
      rw [act, hb, hH.mulVec_eigenvectorBasis]
      ext j; simp
    have h2 : inner ℂ (b i) (P.act k x) = inner ℂ (P.act k (b i)) x := by
      simp only [act, EuclideanSpace.inner_eq_star_dotProduct]
      rw [Matrix.star_mulVec, hH.eq, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
    rw [h2, h1, inner_smul_left, Complex.conj_ofReal]
  have h3 : P.edge k ^ 2 ≤ ‖P.act k x‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (P.act k x)]
    calc P.edge k ^ 2 = P.edge k ^ 2 * ∑ i, ‖inner ℂ (b i) x‖ ^ 2 := by
          rw [b.sum_sq_norm_inner_right, hx]; ring
      _ = ∑ i, P.edge k ^ 2 * ‖inner ℂ (b i) x‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hin, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
          have h4 : P.edge k ≤ |hH.eigenvalues i| := Finset.inf'_le _ (Finset.mem_univ i)
          have := P.edge_nonneg k
          gcongr
  exact le_of_sq_le_sq h3 (norm_nonneg _)

end Pattern

/-! ### Geometry of the three bonds -/

lemma sum_abs_bondDot {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) : ∑ d, |bondDot u d| ≤ 2 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  have h1 : |u.1| ^ 2 + |u.2| ^ 2 = 1 := by rw [sq_abs, sq_abs]; exact hu
  have ha : |u.1| ≤ 1 := by nlinarith [abs_nonneg u.1, sq_nonneg |u.2|]
  have hb : |u.1| + √3 * |u.2| ≤ 2 := by
    nlinarith [sq_nonneg (√3 * |u.1| - |u.2|), abs_nonneg u.1, abs_nonneg u.2,
      mul_nonneg hs.le (abs_nonneg u.2)]
  simp only [Fin.sum_univ_three, bondDot, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, abs_neg]
  have x1 := le_abs_self u.1
  have x2 := neg_abs_le u.1
  have y1 := mul_le_mul_of_nonneg_left (le_abs_self u.2) hs.le
  have y2 := mul_le_mul_of_nonneg_left (neg_abs_le u.2) hs.le
  rcases abs_cases (u.1 / 2 + √3 / 2 * u.2) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (u.1 / 2 - √3 / 2 * u.2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2] <;> linarith

lemma sum_sq_bondDot {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    ∑ d, bondDot u d ^ 2 = 3 / 2 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  simp only [Fin.sum_univ_three, bondDot, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination 3 / 2 * hu + u.2 ^ 2 / 2 * h3

lemma bondDot_line (k u : ℝ × ℝ) (s : ℝ) (d : Fin 3) :
    bondDot (k + s • u) d = bondDot k d + s * bondDot u d := by
  fin_cases d <;> simp [bondDot] <;> ring

/-- Second-order Taylor bound for a phase factor. -/
lemma norm_exp_taylor (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ y ^ 2 / 2 := by
  have key : ∀ y : ℝ, 0 ≤ y → ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ y ^ 2 / 2 := by
    intro y hy
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (x * Complex.I) - 1 - x * Complex.I)
        ((Complex.exp (x * Complex.I) - 1) * Complex.I) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
      exact ((h1.cexp.sub_const 1).sub h1).congr_deriv (by ring)
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
      (B := fun x => x ^ 2 / 2) (B' := fun x => x)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      (by simp) (fun x => ?_) (fun x hx => ?_) ⟨hy, le_rfl⟩
    · exact (((hasDerivAt_id' x).pow 2).div_const 2).congr_deriv (by simp)
    · rw [norm_mul, Complex.norm_I, mul_one, mul_comm]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_of_nonneg hx.1]
  rcases le_total 0 y with h | h
  · exact key y h
  · have h1 := key (-y) (by linarith)
    have e : Complex.exp (((-y : ℝ) : ℂ) * Complex.I) - 1 - ((-y : ℝ) : ℂ) * Complex.I
        = star (Complex.exp (y * Complex.I) - 1 - y * Complex.I) := by
      simp [← Complex.exp_conj]
    rw [e, norm_star, neg_sq] at h1
    exact h1

namespace Pattern

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ} (P : Pattern ι t)

omit [DecidableEq ι] in
/-- Moving along one bond direction with coefficients at most `β` does not increase the norm by
more than `β`, because each atom has at most one bond in that direction. -/
lemma norm_hop_le (d : Fin 3) {c : ι → ℂ} {β : ℝ} (hβ : 0 ≤ β) (hc : ∀ i, ‖c i‖ ≤ β)
    (x : EuclideanSpace ℂ ι) :
    ‖(WithLp.toLp 2 fun i => c i * x (P.partner d i) : EuclideanSpace ℂ ι)‖ ≤ β * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  have h : ∑ i, β ^ 2 * ‖x i‖ ^ 2 = ∑ i, β ^ 2 * ‖x (P.partner d i)‖ ^ 2 :=
    (Equiv.sum_comp (Function.Involutive.toPerm (P.partner d) (P.partner_invol d))
      fun i => β ^ 2 * ‖x i‖ ^ 2).symm
  rw [h]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [norm_mul, mul_pow]
  have := hc i
  gcongr

/-- Derivative of `act` along the direction `u`. -/
noncomputable def velocity (k u : ℝ × ℝ) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  ∑ d, WithLp.toLp 2 fun i =>
    P.amp d i * P.phase k d i * ((P.side i * bondDot u d : ℝ) * Complex.I) * x (P.partner d i)

omit [Fintype ι] [DecidableEq ι] in
lemma norm_phase (k : ℝ × ℝ) (d : Fin 3) (i : ι) : ‖P.phase k d i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] in
lemma norm_velocity_le (ht : 0 ≤ t) (k : ℝ × ℝ) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (x : EuclideanSpace ℂ ι) : ‖P.velocity k u x‖ ≤ 2 * t * ‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ d, t * |bondDot u d| * ‖x‖ := by
        refine Finset.sum_le_sum fun d _ => P.norm_hop_le d (by positivity) (fun i => ?_) x
        rw [norm_mul, norm_mul, norm_mul, P.norm_phase, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, P.side_abs]
        have := P.amp_le d i
        simp only [mul_one, one_mul]
        gcongr
    _ = t * (∑ d, |bondDot u d|) * ‖x‖ := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ t * 2 * ‖x‖ := by have := sum_abs_bondDot hu; gcongr
    _ = _ := by ring

lemma norm_act_taylor (ht : 0 ≤ t) (k : ℝ × ℝ) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (x : EuclideanSpace ℂ ι) (s : ℝ) :
    ‖P.act (k + s • u) x - P.act k x - (s : ℂ) • P.velocity k u x‖ ≤ 3 / 4 * t * s ^ 2 * ‖x‖ := by
  have e : P.act (k + s • u) x - P.act k x - (s : ℂ) • P.velocity k u x
      = ∑ d, WithLp.toLp 2 fun i => (P.amp d i * P.phase k d i
        * (Complex.exp ((P.side i * (s * bondDot u d) : ℝ) * Complex.I) - 1
          - (P.side i * (s * bondDot u d) : ℝ) * Complex.I)) * x (P.partner d i) := by
    ext i
    have hp : ∀ d, P.phase (k + s • u) d i = P.phase k d i
        * Complex.exp ((P.side i * (s * bondDot u d) : ℝ) * Complex.I) := by
      intro d
      rw [phase, phase, ← Complex.exp_add, bondDot_line]
      congr 1; push_cast; ring
    simp only [velocity, PiLp.sub_apply, PiLp.smul_apply, act_apply, hp, WithLp.ofLp_sum,
      Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast; ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ d, t * ((s * bondDot u d) ^ 2 / 2) * ‖x‖ := by
        refine Finset.sum_le_sum fun d _ => P.norm_hop_le d (by positivity) (fun i => ?_) x
        rw [norm_mul, norm_mul, P.norm_phase, mul_one]
        have h1 := norm_exp_taylor (P.side i * (s * bondDot u d))
        have h2 : (P.side i * (s * bondDot u d)) ^ 2 = (s * bondDot u d) ^ 2 := by
          rw [mul_pow, ← sq_abs (P.side i), P.side_abs]; ring
        rw [h2] at h1
        have := P.amp_le d i
        gcongr
    _ = t * s ^ 2 / 2 * (∑ d, bondDot u d ^ 2) * ‖x‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = _ := by rw [sum_sq_bondDot hu]; ring

variable [Nonempty ι]

/-- **The band above a gap cannot rise quickly.** Let `k₀` be a local minimum of `edge`, with value
`E₀`. Then in every direction and at every distance `s`,
`edge (k₀ + s u) ≤ √(E₀² + (2 t s)²) + (3/4) t s²`. This holds for every pattern of holes, any size
of the repeat unit, any on-site energies and any weakening of bonds. -/
theorem edge_growth (ht : 0 ≤ t) {k₀ : ℝ × ℝ} (hmin : IsLocalMin P.edge k₀) {u : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (s : ℝ) :
    P.edge (k₀ + s • u) ≤ √(P.edge k₀ ^ 2 + (2 * t * s) ^ 2) + 3 / 4 * t * s ^ 2 := by
  obtain ⟨x, hx, hxE⟩ := P.exists_state k₀
  set y := P.act k₀ x with hy
  set v := P.velocity k₀ u x with hv
  have hT := fun s => P.norm_act_taylor ht k₀ hu x s
  simp only [hx, mul_one] at hT
  -- the state's energy is stationary at `k₀`
  have hder : HasDerivAt (fun s : ℝ => P.act (k₀ + s • u) x) v 0 := by
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => s ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound (3 / 4 * t) (Eventually.of_forall fun s => ?_)
      have := hT s
      simpa [abs_of_nonneg (sq_nonneg s)] using this
    · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)
  have hline : Continuous fun s : ℝ => k₀ + s • u := by fun_prop
  have hloc : IsLocalMin (fun s : ℝ => ‖P.act (k₀ + s • u) x‖ ^ 2) 0 := by
    have h0 : Tendsto (fun s : ℝ => k₀ + s • u) (𝓝 0) (𝓝 k₀) := by
      simpa using hline.tendsto 0
    filter_upwards [h0.eventually hmin] with s hs
    simp only [zero_smul, add_zero]
    rw [← hy, hxE]
    have h1 := P.edge_le (k₀ + s • u) x hx
    have h2 := P.edge_nonneg k₀
    gcongr
    exact hs.trans h1
  have hcross : inner ℝ y v = 0 := by
    have h1 := hloc.hasDerivAt_eq_zero hder.norm_sq
    simp only [zero_smul, add_zero] at h1
    rw [← hy] at h1
    linarith
  have hvn : ‖v‖ ≤ 2 * t := by simpa [hx] using P.norm_velocity_le ht k₀ hu x
  have hlin : ‖y + (s : ℂ) • v‖ ≤ √(P.edge k₀ ^ 2 + (2 * t * s) ^ 2) := by
    refine le_sqrt_of_sq_le ?_
    have h1 : (s : ℂ) • v = s • v := by ext i; simp
    rw [h1, norm_add_sq_real, inner_smul_right, hcross, hxE, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    have : ‖v‖ ^ 2 ≤ (2 * t) ^ 2 := by gcongr
    nlinarith [sq_nonneg s]
  calc P.edge (k₀ + s • u) ≤ ‖P.act (k₀ + s • u) x‖ := P.edge_le _ x hx
    _ = ‖(y + (s : ℂ) • v) + (P.act (k₀ + s • u) x - y - (s : ℂ) • v)‖ := by
        rw [sub_sub, add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hlin (hT s))

/-- **Gap against mass.** If the band near its edge `E₀ > 0` has effective mass `m` in the direction
`u`, that is `edge (k₀ + s u) = E₀ + s² / (2 m) + o(s²)`, then `1 / m ≤ 4 t² / E₀ + (3/2) t`.
In terms of the gap `E_g = 2 E₀` this reads `1 / m ≤ 8 t² / E_g + (3/2) t` (units: `ħ = 1`, bond
length 1). -/
theorem inverse_mass_le (ht : 0 ≤ t) {k₀ : ℝ × ℝ} (hmin : IsLocalMin P.edge k₀)
    (hE : 0 < P.edge k₀) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) {m : ℝ}
    (hm : Tendsto (fun s : ℝ => (P.edge (k₀ + s • u) - P.edge k₀) / s ^ 2) (𝓝[>] 0)
      (𝓝 (1 / (2 * m)))) :
    1 / m ≤ 4 * t ^ 2 / P.edge k₀ + 3 / 2 * t := by
  have h : 1 / (2 * m) ≤ 2 * t ^ 2 / P.edge k₀ + 3 / 4 * t := by
    refine le_of_tendsto hm ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    rw [div_le_iff₀ (by positivity)]
    have h1 := P.edge_growth ht hmin hu s
    have h2 : √(P.edge k₀ ^ 2 + (2 * t * s) ^ 2) ≤ P.edge k₀ + 2 * t ^ 2 * s ^ 2 / P.edge k₀ := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have e : (P.edge k₀ + 2 * t ^ 2 * s ^ 2 / P.edge k₀) ^ 2
          = P.edge k₀ ^ 2 + (2 * t * s) ^ 2 + (2 * t ^ 2 * s ^ 2 / P.edge k₀) ^ 2 := by
        field_simp; ring
      rw [e]
      linarith [sq_nonneg (2 * t ^ 2 * s ^ 2 / P.edge k₀)]
    have e : (2 * t ^ 2 / P.edge k₀ + 3 / 4 * t) * s ^ 2
        = 2 * t ^ 2 * s ^ 2 / P.edge k₀ + 3 / 4 * t * s ^ 2 := by ring
    rw [e]; linarith
  have e1 : 1 / m = 2 * (1 / (2 * m)) := by
    by_cases h0 : m = 0
    · simp [h0]
    · field_simp
  rw [e1]
  calc 2 * (1 / (2 * m)) ≤ 2 * (2 * t ^ 2 / P.edge k₀ + 3 / 4 * t) := by gcongr
    _ = _ := by ring

end Pattern

/-! ### Every way of removing atoms from a sheet is a pattern -/

/-- Neighbour of an atom in an `N₁ × N₂` sheet with periodic boundary conditions. `false` and `true`
label the two atoms of a cell; the cell shifts are those of `hop`. -/
def sheetPartner (N₁ N₂ : ℕ) (d : Fin 3) (i : (ZMod N₁ × ZMod N₂) × Bool) :
    (ZMod N₁ × ZMod N₂) × Bool :=
  let a : ZMod N₁ × ZMod N₂ := ![(1, 0), (0, 1), (0, 0)] d
  if i.2 then (i.1 - a, false) else (i.1 + a, true)

lemma sheetPartner_invol (N₁ N₂ : ℕ) (d : Fin 3) (i : (ZMod N₁ × ZMod N₂) × Bool) :
    sheetPartner N₁ N₂ d (sheetPartner N₁ N₂ d i) = i := by
  obtain ⟨r, b⟩ := i
  cases b <;> simp [sheetPartner]

/-- The sheet from which every atom outside `S` has been removed. The remaining bonds all have
hopping `t`. -/
noncomputable def holeyPattern (N₁ N₂ : ℕ) (S : Set ((ZMod N₁ × ZMod N₂) × Bool))
    [DecidablePred (· ∈ S)] {t : ℝ} (ht : 0 ≤ t) : Pattern S t where
  side i := if i.1.2 then -1 else 1
  onsite _ := 0
  partner d i := if h : sheetPartner N₁ N₂ d i.1 ∈ S then ⟨sheetPartner N₁ N₂ d i.1, h⟩ else i
  amp d i := if sheetPartner N₁ N₂ d i.1 ∈ S then (t : ℂ) else 0
  partner_invol d i := by
    by_cases h : sheetPartner N₁ N₂ d i.1 ∈ S
    · simp [h, sheetPartner_invol]
    · simp [h]
  amp_le d i := by
    split_ifs
    · rw [Complex.norm_of_nonneg ht]
    · simpa using ht
  amp_symm d i := by
    by_cases h : sheetPartner N₁ N₂ d i.1 ∈ S
    · simp [h, sheetPartner_invol]
    · simp [h]
  side_partner d i h := by
    have hS : sheetPartner N₁ N₂ d i.1 ∈ S := by
      by_contra hS
      simp [hS] at h
    obtain ⟨⟨r, b⟩, hi⟩ := i
    cases b <;> simp_all [sheetPartner]
  side_abs i := by split_ifs <;> simp

end GrapheneLowTemp
