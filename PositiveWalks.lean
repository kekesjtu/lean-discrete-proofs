import HankelLead

/-!
# A lower bound that survives finite-section limits

When all minors of the two unscaled steps are nonnegative, the contribution
isolated by the first-term calculation is itself a lower bound at any
nonnegative parameter. No uniform convergence in that parameter is required.
-/
set_option autoImplicit false
noncomputable section

namespace GradedWalk
open Matrix Finset
open scoped Classical

variable {k m n : ℕ}

/-- Total nonnegativity, using increasing row and column lists. -/
def TN (C : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ r, ∀ p : Pick r m, ∀ q : Pick r n, 0 ≤ (C.submatrix p.val q.val).det

theorem TN.transpose {C : Matrix (Fin m) (Fin n) ℝ} (hc : TN C) : TN Cᵀ := by
  intro r p q
  rw [← transpose_submatrix, det_transpose]
  exact hc _ _ _

/-- Bound on a distinguished minor, plus the signs needed in the next step. -/
structure Bound (x : ℝ) (w : ℕ → ℕ) (h : k ≤ n) (q : ℕ)
    (Y : Matrix (Fin n) (Fin k) ℝ) (v : ℝ) : Prop where
  coeff : 0 ≤ v
  all : ∀ p : Pick k n, 0 ≤ (Y.submatrix p.val id).det
  top : x ^ (base w k + q) * v ≤ (Y.submatrix (initial h).val id).det

variable {x v z : ℝ} {a b : ℕ → ℕ} {u q : ℕ}
  {hn : k ≤ n} {hm : k ≤ m} {Y : Matrix (Fin n) (Fin k) ℝ}
  {C : Matrix (Fin m) (Fin n) ℝ}

theorem Bound.through (hy : Bound x b hn q Y v) (hx : 0 ≤ x)
    (a : ℕ → ℕ) (c : ℕ) (hc : TN C) (p : Pick k m) :
    x ^ (mass a p + (q + k*c + 2*base b k)) *
        ((C.submatrix p.val (initial hn).val).det * v) ≤
      ((layer x a b c C * Y).submatrix p.val id).det := by
  let L := layer x a b c C
  change _ ≤ (L.submatrix p.val id * Y).det
  rw [binet]
  have nn (s : Pick k n) : 0 ≤ ((L.submatrix p.val id).submatrix id s.val).det := by
    change 0 ≤ ((layer x a b c C).submatrix p.val s.val).det
    rw [layer_minor x a b c C p s]
    exact mul_nonneg (pow_nonneg hx _) (hc _ _ _)
  apply le_trans _ (single_le_sum (fun s _ => mul_nonneg (nn s) (hy.all s))
    (mem_univ (initial hn)))
  apply le_trans _ (mul_le_mul_of_nonneg_left hy.top (nn (initial hn)))
  change _ ≤ ((layer x a b c C).submatrix p.val (initial hn).val).det * _
  rw [layer_minor x a b c C p (initial hn), mass_initial,
    show mass a p + (q + k*c + 2*base b k) =
      mass a p + base b k + k*c + (base b k + q) by omega, pow_add x _ (base b k + q)]
  exact le_of_eq (by ring)

theorem Bound.advance (hy : Bound x b hn q Y v) (hx : 0 ≤ x)
    (a : ℕ → ℕ) (c : ℕ) (hc : TN C) (hm : k ≤ m) :
    Bound x a hm (q + k*c + 2*base b k) (layer x a b c C * Y)
      (corner C hm hn * v) where
  coeff := mul_nonneg (hc _ _ _) hy.coeff
  all p := le_trans (mul_nonneg (pow_nonneg hx _) (mul_nonneg (hc _ _ _) hy.coeff))
    (hy.through hx a c hc p)
  top := hy.through hx a c hc (initial hm)

theorem Bound.pair {X : Matrix (Fin n) (Fin k) ℝ}
    (hx : Bound x a hn u X z) (hy : Bound x a hn q Y v) (hp : 0 ≤ x) :
    x ^ (u + q + 2*base a k) * (z*v) ≤ (Xᵀ * Y).det := by
  rw [binet]
  simp_rw [← transpose_submatrix, det_transpose]
  apply le_trans _ (single_le_sum (fun p _ => mul_nonneg (hx.all p) (hy.all p))
    (mem_univ (initial hn)))
  apply le_trans _ (mul_le_mul hx.top hy.top (mul_nonneg (pow_nonneg hp _) hy.coeff)
    (hx.all (initial hn)))
  rw [show u + q + 2*base a k = base a k + u + (base a k + q) by omega,
    pow_add x _ (base a k + q)]
  exact le_of_eq (by ring)

namespace Steps

variable {T : Steps ℝ m n} {Z : Matrix (Fin m) (Fin k) ℝ}

/-- Order assumptions on the two unscaled matrices. -/
structure Good (T : Steps ℝ m n) : Prop where
  out : TN T.C
  back : TN T.D

theorem Good.reverse (ht : T.Good) : T.rev.Good :=
  ⟨ht.back.transpose, ht.out.transpose⟩

theorem Good.rows (ht : T.Good) (hx : 0 ≤ x)
    (hz : Bound x T.a hm q Z v) (hn : k ≤ n) (p : Pick k m) :
    x ^ (mass T.a p + (q + T.cost k)) *
        ((T.C.submatrix p.val (initial hn).val).det * corner T.D hn hm * v) ≤
      ((T.transfer x * Z).submatrix p.val id).det := by
  have f := hz.advance hx T.b T.d ht.back hn
  have g := f.through hx T.a T.c ht.out p
  rw [transfer, Matrix.mul_assoc, mul_assoc _ (corner _ _ _)]
  simpa only [cost, Nat.add_assoc] using g

theorem Good.step (ht : T.Good) (hx : 0 ≤ x) (hz : Bound x T.a hm q Z v) (hn : k ≤ n) :
    Bound x T.a hm (q + T.cost k) (T.transfer x * Z) (T.stay hm hn * v) where
  coeff := mul_nonneg (mul_nonneg (ht.out _ _ _) (ht.back _ _ _)) hz.coeff
  all p := le_trans (mul_nonneg (pow_nonneg hx _)
    (mul_nonneg (mul_nonneg (ht.out _ _ _) (ht.back _ _ _)) hz.coeff)) (ht.rows hx hz hn p)
  top := ht.rows hx hz hn (initial hm)

theorem Good.power (ht : T.Good) (hx : 0 ≤ x)
    (hz : Bound x T.a hm q Z v) (hn : k ≤ n) (j : ℕ) :
    Bound x T.a hm (q + j * T.cost k) (T.transfer x ^ j * Z)
      (T.stay hm hn ^ j * v) := by
  induction j with
  | zero => simpa using hz
  | succ j ih =>
    rw [pow_succ', Matrix.mul_assoc, pow_succ', mul_assoc, Nat.succ_mul, ← Nat.add_assoc]
    exact ht.step hx ih hn

variable [NeZero m]

private theorem Good.begin (ht : T.Good) (hx : 0 ≤ x) (hz : Bound x T.a hm q Z v)
    (hle : k+1 ≤ m) (hr : k ≤ n) :
    Bound x T.a hle (q + T.cost k) (start (T.transfer x * Z))
      (T.lift hle hr * v) where
  coeff := mul_nonneg (mul_nonneg (ht.out _ _ _) (ht.back _ _ _)) hz.coeff
  all p := by
    rw [det_start]
    split
    · exact (ht.step hx hz hr).all ⟨p.val ∘ Fin.succ, p.property.comp Fin.strictMono_succ⟩
    · exact le_rfl
  top := by
    rw [det_start, if_pos (show (initial hle).val 0 = 0 from rfl)]
    have e : base T.a (k+1) = mass T.a (offset hle) := by
      rw [base, Fin.sum_univ_succ, Fin.val_zero, T.root, zero_add]
      rfl
    rw [e]
    exact ht.rows hx hz hr (offset hle)

theorem Good.walks_bound (ht : T.Good) (hx : 0 ≤ x)
    (g : Fin k → ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    Bound x T.a hm (T.degree k g) (walks (T.transfer x) g) (T.factor k g hm hn) := by
  induction k with
  | zero =>
    constructor
    · simp [factor]
    · intro p
      simp
    · simp [degree, base, factor]
  | succ k ih =>
    have h := ih (g ∘ Fin.succ) (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hn)
    have s := ht.begin hx h hm (Nat.le_of_succ_le hn)
    rw [walks_step]
    exact ht.power hx s hn (g 0)

/-- A specific nonnegative contribution to every Hankel minor. -/
theorem Good.minor_bound (ht : T.Good) (hx : 0 ≤ x) (g h : Fin k → ℕ)
    (hm : k ≤ m) (hn : k ≤ n) :
    x ^ (T.rev.degree k g + T.degree k h + 2*base T.a k) *
      (T.rev.factor k g hm hn * T.factor k h hm hn) ≤
      (hankel (T.transfer x) g h).det := by
  rw [hankel_pair, ← T.rev_transfer]
  exact (ht.reverse.walks_bound hx g hm hn).pair (ht.walks_bound hx h hm hn) hx

end Steps

namespace LinearGrades

variable [NeZero m]

/-- The right hand side can use an arbitrarily large section.
The bound on the left uses only the initial `k` rows and columns. -/
theorem block_bound (hc : TN C) (hx : 0 ≤ x) (s : ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    x ^ exponent k s * first C s hm hn ≤ (block C x k s).det := by
  have good : (linear C).Good := ⟨hc, hc.transpose⟩
  have h := good.minor_bound hx (delay s) (fun _ => 0) hm hn
  rw [linear_rev, linear_transfer, delay_factor, no_gap_factor, delay_degree] at h
  have hdeg : (linear C).degree k (fun _ => 0) + 2*k^2*s +
      (linear C).degree k (fun _ => 0) + 2*base (linear C).a k = exponent k s := by
    have t := Nat.eq_div_of_mul_eq_left (by decide : 3 ≠ 0) (no_gap_degree C k)
    rw [exponent, ← t, show (linear C).a = id from rfl]
    ring
  rw [hdeg, mul_assoc (corner C hm hn ^ (2*s)), ← pow_two] at h
  have he : block C x k s =
      hankel (band x C * (band x C)ᵀ) (delay s) (fun _ => 0) := by
    ext i j
    simp only [block, of_apply, hankel, moment, delay_time]
    have z : time (fun _ => 0) j = j.val := by simp [time]
    rw [z]
  rw [he]
  exact h

end LinearGrades

end GradedWalk
