import ReturnSeries
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A class of moment inputs for the graded return theorem

We include an elementary proof of the classical positivity of generalized
Vandermonde matrices. It is used only to check a sufficient condition on
the input. The positive quadrature rules in that condition may change with
the order of the requested section.
-/
set_option autoImplicit false
noncomputable section

namespace GradedWalk.MomentInputs

open Finset Matrix Sections LinearGrades Polynomial
open scoped Classical

variable {k n : ℕ}

/-- Rows are nodes, columns are nonnegative integer powers. -/
def powers (t : Fin k → ℝ) (p : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  of fun i j => t i ^ p j

private theorem expand (t : Fin k → ℝ) (s : Fin k → Finset ℕ)
    (w : Fin k → ℕ → ℝ) :
    (of fun i j => ∑ l ∈ s j, t i ^ l * w j l).det =
      ∑ p ∈ Fintype.piFinset s, (powers t p).det * ∏ j, w j (p j) := by
  simp only [det_apply', of_apply, powers, prod_univ_sum, Finset.mul_sum,
    prod_mul_distrib, sum_mul, mul_assoc]
  rw [sum_comm]

/-- Strict positivity of generalized Vandermonde determinants. Consecutive
column differences give disjoint intervals of exponents in the induction. -/
theorem powers_pos (t : Fin k → ℝ) (p : Fin k → ℕ) (ht : StrictMono t)
    (hp : StrictMono p) (hn : ∀ i, 0 < t i) : 0 < (powers t p).det := by
  induction k with
  | zero => simp
  | succ k ih =>
    let s : Fin k → Finset ℕ := fun j => Ico (p j.castSucc) (p j.succ)
    let w : Fin k → ℕ → ℝ := fun j r => t 0 ^ (p j.succ - 1 - r)
    let D : Matrix (Fin k) (Fin k) ℝ :=
      of fun i j => ∑ r ∈ s j, t i.succ ^ r * w j r
    have hD : 0 < D.det := by
      unfold D
      rw [expand (fun i : Fin k => t i.succ) s w]
      apply Finset.sum_pos
      · intro f hf
        have hf' (j : Fin k) : p j.castSucc ≤ f j ∧ f j < p j.succ :=
          mem_Ico.mp (Fintype.mem_piFinset.mp hf j)
        have hi : StrictMono f := by
          intro i j hij
          exact lt_of_lt_of_le (hf' i).2 ((hp.monotone
            (Fin.succ_le_castSucc_iff.mpr hij)).trans (hf' j).1)
        exact mul_pos (ih _ f (ht.comp Fin.strictMono_succ) hi (fun i => hn i.succ))
          (Finset.prod_pos fun _ _ => pow_pos (hn 0) _)
      · refine ⟨fun i => p i.castSucc, Fintype.mem_piFinset.mpr ?_⟩
        intro i
        exact mem_Ico.mpr ⟨le_rfl, hp (Fin.castSucc_lt_succ _)⟩
    let A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
      of fun i j => Fin.cases (t i ^ p 0)
        (fun l => (t i - t 0) * ∑ r ∈ s l, t i ^ r * w l r) j
    have he : (powers t p).det = A.det := by
      apply det_eq_of_forall_col_eq_smul_add_pred
        (fun j => t 0 ^ (p j.succ - p j.castSucc))
      · intro i
        simp [powers, A]
      · intro i j
        simp only [A, of_apply, Fin.cases_succ, s, w, powers]
        rw [mul_geom_sum₂_Ico _ _ (hp (Fin.castSucc_lt_succ j)).le]
        ring
    have hm : A.submatrix Fin.succ Fin.succ =
        of fun i j => (t i.succ - t 0) * D i j := by
      ext i j
      simp [A, D]
    rw [he, det_succ_row_zero, Finset.sum_eq_single 0]
    · rw [Fin.succAbove_zero, hm, det_mul_column]
      have hprod : 0 < ∏ i : Fin k, (t i.succ - t 0) :=
        Finset.prod_pos fun i _ => sub_pos.mpr (ht (Fin.succ_pos i))
      simp only [Fin.val_zero, pow_zero, one_mul]
      have ha : A 0 0 = t 0 ^ p 0 := by simp [A]
      rw [ha]
      exact mul_pos (pow_pos (hn 0) _) (mul_pos hprod hD)
    · intro j _ hj
      cases j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ j => simp [A]
    · simp

/-- Exact positive quadrature of every order, with the usual degree `2r-1`. -/
def PositiveRules (m : ℕ → ℝ) : Prop :=
  ∀ r : ℕ, ∃ t w : Fin r → ℝ, StrictMono t ∧ (∀ i, 0 < t i) ∧ (∀ i, 0 < w i) ∧
    ∀ j < 2*r, m j = ∑ i : Fin r, w i * t i ^ j

variable {m u v : ℕ → ℝ}

/-- Strict positivity at any two increasing lists of exponents. -/
theorem strict_moment (hm : PositiveRules m) (p q : Fin k → ℕ)
    (hp : StrictMono p) (hq : StrictMono q) :
    0 < (of fun i j => m (p i + q j)).det := by
  let r := k + univ.sup p + univ.sup q + 1
  have hk : k ≤ r := by unfold r; omega
  obtain ⟨t, w, ht, hpos, hw, he⟩ := hm r
  let U : Matrix (Fin k) (Fin r) ℝ := of fun i l => t l ^ p i
  let V : Matrix (Fin r) (Fin k) ℝ := of fun l j => w l * t l ^ q j
  have heq : (of fun i j => m (p i + q j)) = U * V := by
    ext i j
    have pi : p i ≤ univ.sup p := Finset.le_sup (f := p) (mem_univ _)
    have qj : q j ≤ univ.sup q := Finset.le_sup (f := q) (mem_univ _)
    rw [of_apply, he _ (by unfold r; omega), Matrix.mul_apply]
    apply sum_congr rfl
    intro l _
    simp only [U, V, of_apply, pow_add]
    ring
  rw [heq, binet]
  apply Finset.sum_pos
  · intro s _
    have hs := ht.comp s.property
    have hts (i : Fin k) : 0 < (t ∘ s.val) i := hpos _
    have hu : (U.submatrix id s.val) = (powers (t ∘ s.val) p)ᵀ := rfl
    have hv : (V.submatrix s.val id) =
        of fun i j => (w ∘ s.val) i * powers (t ∘ s.val) q i j := rfl
    rw [hu, det_transpose, hv, det_mul_column]
    exact mul_pos (powers_pos _ p hs hp hts)
      (mul_pos (prod_pos fun _ _ => hw _) (powers_pos _ q hs hq hts))
  · exact ⟨initial hk, mem_univ _⟩

/-- Independent positive row and column factors. -/
def weighted (m u v : ℕ → ℝ) (i j : ℕ) : ℝ := u i * (v j * m (i+j))

theorem strict_weighted (hm : PositiveRules m) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (p q : Fin k → ℕ) (hp : StrictMono p) (hq : StrictMono q) :
    0 < (of fun i j => weighted m u v (p i) (q j)).det := by
  have he : (of fun i j => weighted m u v (p i) (q j)) =
      of fun i j => (u ∘ p) i * (of fun a b => (v ∘ q) b * m (p a + q b)) i j := rfl
  rw [he, det_mul_column, det_mul_row]
  exact mul_pos (prod_pos fun _ _ => hu _)
    (mul_pos (prod_pos fun _ _ => hv _) (strict_moment hm p q hp hq))

theorem admissible (hm : PositiveRules m) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    Admissible (weighted m u v) where
  tn _ _ p q := (strict_weighted hm hu hv _ _
    (Fin.val_strictMono.comp p.property) (Fin.val_strictMono.comp q.property)).le
  main n := strict_weighted hm hu hv _ _ (@Fin.val_strictMono n) Fin.val_strictMono
  next n := strict_weighted hm hu hv (fun i : Fin n => i.val + 1) Fin.val
    (fun _ _ h => Nat.succ_lt_succ h) Fin.val_strictMono

/-- Application to two-sided diagonal scalings of a moment array. -/
theorem moment_return_nonrational {x M q : ℝ}
    (hm : PositiveRules m) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hx : 0 < x) (h : Envelope (weighted m u v) x M q)
    (P Q : ℝ[X]) (hq : Q ≠ 0) :
    (Q : PowerSeries ℝ) * PowerSeries.mk (returns (weighted m u v) x) ≠ (P : PowerSeries ℝ) :=
  return_series_nonrational (admissible hm hu hv) hx h P Q hq


/-- Row and column scales used in the two odd residue classes. -/
def scale (r : ℕ) : ℝ := Real.sqrt r / r.factorial
def oddArray (m : ℕ → ℝ) := weighted m (fun i => scale (4*i+1)) (fun j => scale (4*j+3))

private theorem scale_pos {r : ℕ} (hr : 0 < r) : 0 < scale r :=
  div_pos (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hr)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

private theorem growth {i j r : ℕ} (h : i+j = r+1) :
    scale i * scale j * (r.factorial : ℝ) ≤ 2^(i+j) := by
  have hr : 0 < i+j := by omega
  have fac : ((i+j).choose i : ℝ) * i.factorial * j.factorial = (i+j).factorial := by
    have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at he
    exact_mod_cast he
  have he : ((i+j).choose i : ℝ) ≤ 2^(i+j) := by
    exact_mod_cast (Nat.choose_le_two_pow (i+j) i hr).le
  have hs : Real.sqrt i * Real.sqrt j ≤ (↑(i+j) : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_le_iff, Nat.cast_add]
    constructor
    · positivity
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg j)]
  apply le_trans _ he
  rw [scale, scale, ← mul_div_mul_comm, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity : (0 : ℝ) < i.factorial * (j.factorial : ℝ)), ← mul_assoc, fac]
  refine (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg r.factorial)).trans ?_
  rw [h, Nat.factorial_succ, Nat.cast_mul]

private theorem positive (hm : PositiveRules m) (r : ℕ) : 0 < m r := by
  obtain ⟨t, w, _, ht, hw, he⟩ := hm (r+1)
  rw [he _ (by omega)]
  exact sum_pos (fun i _ => mul_pos (hw i) (pow_pos (ht i) _)) univ_nonempty

theorem odd_envelope {x A : ℝ} (hm : PositiveRules m)
    (ha : 0 ≤ A) (hg : ∀ r, m r ≤ A * (4*r+3).factorial)
    (hx : 0 < x) (ht : 16*x < 1) :
    Envelope (oddArray m) x (A*(16*x)) (16*x) where
  scale := by positivity
  sign := by positivity
  small := ht
  entries i j := by
    let l := 4*i+1
    let r := 4*j+3
    have hl : 0 < scale l := scale_pos (by unfold l; omega)
    have hr : 0 < scale r := scale_pos (by unfold r; omega)
    change 0 ≤ x^(i+j+1) * (scale l * (scale r * m (i+j))) ∧
      x^(i+j+1) * (scale l * (scale r * m (i+j))) ≤ _
    constructor
    · exact (mul_pos (pow_pos hx _) (mul_pos hl (mul_pos hr (positive hm _)))).le
    have hp : l+r = 4*(i+j+1) := by unfold l r; omega
    have h1 := growth (i := l) (j := r) (r := 4*(i+j)+3) (by omega)
    rw [hp, pow_mul, show (2 : ℝ)^4 = 16 by norm_num] at h1
    have h2 : scale l * (scale r * m (i+j)) ≤ A * 16^(i+j+1) := by
      calc
        _ ≤ scale l * (scale r * (A * (4*(i+j)+3).factorial)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg _) hr.le) hl.le
        _ = A * (scale l * scale r * (4*(i+j)+3).factorial) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 ha
    apply (mul_le_mul_of_nonneg_left h2 (pow_pos hx _).le).trans
    exact le_of_eq (by rw [mul_pow, pow_succ, pow_succ]; ring)

/-- Odd-residue specialization. An input moment bound by `A (4r+3)!` is enough
on the whole interval `0 < x < 1/16`. -/
theorem odd_nonrational {x A : ℝ} (hm : PositiveRules m)
    (ha : 0 ≤ A) (hg : ∀ r, m r ≤ A * (4*r+3).factorial)
    (hx : 0 < x) (ht : 16*x < 1)
    (P Q : ℝ[X]) (hq : Q ≠ 0) :
    (Q : PowerSeries ℝ) * PowerSeries.mk (returns (oddArray m) x) ≠ (P : PowerSeries ℝ) := by
  have hs := odd_envelope hm ha hg hx ht
  exact return_series_nonrational
    (admissible hm (u := fun i => scale (4*i+1)) (v := fun j => scale (4*j+3))
      (fun _ => scale_pos (by omega)) (fun _ => scale_pos (by omega))) hx hs P Q hq

end GradedWalk.MomentInputs
