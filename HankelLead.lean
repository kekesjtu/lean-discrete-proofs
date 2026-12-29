import GradedWalks
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A cubic exponent and a product of border minors

Take an arbitrary rectangular matrix `B`, set `H i j = x^(i+j+1) * B i j`,
and form the return moments of `H * Hᵀ` at index zero. The formulas below
apply to all square blocks starting at moment `s`, including the empty block.
-/
set_option autoImplicit false
noncomputable section

namespace GradedWalk
namespace LinearGrades

open Matrix Finset Polynomial
open scoped Classical

variable {R : Type*} [CommRing R] {k m n : ℕ}

def linear (B : Matrix (Fin m) (Fin n) R) : Steps R m n :=
  ⟨id, id, strictMono_id, strictMono_id, rfl, 1, 1, B, Bᵀ⟩

def band (x : R) (B : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  of fun i j => x ^ (i.val + j.val + 1) * B i j

def delay (s : ℕ) (i : Fin k) : ℕ := if i.val = 0 then s else 0

def exponent (k s : ℕ) := k * (k-1) * (4*k+1) / 3 + 2*k^2*s

/-- Leading `r` rows with row zero replaced by row `r` and the rows put in order. -/
def lower (B : Matrix (Fin m) (Fin n) R) (hm : k+1 ≤ m) (hn : k ≤ n) : R :=
  (B.submatrix (offset hm).val (initial hn).val).det

/-- The product of leading and one-row-shifted minors for `0 ≤ r < k`. -/
def borders (B : Matrix (Fin m) (Fin n) R) (hm : k ≤ m) (hn : k ≤ n) : R :=
  ∏ r : Fin k, corner B (r.isLt.le.trans hm) (r.isLt.le.trans hn) *
    lower B (r.isLt.trans_le hm) (r.isLt.le.trans hn)

def first (B : Matrix (Fin m) (Fin n) R) (s : ℕ) (hm : k ≤ m) (hn : k ≤ n) : R :=
  corner B hm hn ^ (2*s) * borders B hm hn ^ 2

theorem base_twice (k : ℕ) : 2 * base id k + k = k ^ 2 := by
  induction k with
  | zero => simp [base]
  | succ k ih =>
    have e : base id (k+1) = base id k + k := by
      rw [base, Fin.sum_univ_castSucc]
      rfl
    rw [e]
    calc
      _ = 2*base id k + k + 2*k + 1 := by ring
      _ = _ := by rw [ih]; ring

variable (B : Matrix (Fin m) (Fin n) R)

theorem linear_transfer (x : R) :
    (linear B).transfer x = band x B * (band x B)ᵀ := by
  have e : layer x id id 1 Bᵀ = (band x B)ᵀ := by
    ext i j
    simp only [layer, of_apply, transpose_apply, band, id_eq]
    rw [add_comm i.val j.val]
  simp only [Steps.transfer, linear, e]
  rfl

omit [CommRing R] in
theorem linear_rev : (linear B).rev = linear B := by
  simp [linear, Steps.rev]

omit [CommRing R] in
theorem linear_cost (k : ℕ) : (linear B).cost k = 2*k^2 := by
  change k*1+2*base id k+k*1+2*base id k = _
  have h := base_twice k
  omega

omit [CommRing R] in
theorem no_gap_step (k : ℕ) :
    (linear B).degree (k+1) (fun _ => 0) =
    (linear B).degree k (fun _ => 0) + 2*k^2 := by
  rw [Steps.degree, zero_mul, add_zero, linear_cost]
  rfl

omit [CommRing R] in
theorem no_gap_degree (k : ℕ) :
    (2*(linear B).degree k (fun _ => 0) + 2*base id k)*3 =
      k*(k-1)*(4*k+1) := by
  have aux (r : ℕ) : (2*(linear B).degree r (fun _ => 0) + 2*base id r)*3 +
      (3*r^2 + r) = 4*r^3 := by
    induction r with
    | zero => simp [Steps.degree, base]
    | succ r ih =>
      have e : base id (r+1) = base id r + r := by
        rw [base, Fin.sum_univ_castSucc]
        rfl
      rw [no_gap_step, e]
      calc
        _ = (2*(linear B).degree r (fun _ => 0) + 2*base id r)*3 +
            (3*r^2 + r) + (12*r^2 + 12*r + 4) := by ring
        _ = _ := by rw [ih]; ring
  cases k with
  | zero => simp [Steps.degree, base]
  | succ k =>
    rw [Nat.succ_sub_one]
    have e : (k+1)*k*(4*(k+1)+1) + (3*(k+1)^2 + (k+1)) = 4*(k+1)^3 := by ring
    exact Nat.add_right_cancel ((aux (k+1)).trans e.symm)

omit [CommRing R] in
theorem delay_degree (k s : ℕ) :
    (linear B).degree k (delay s) =
      (linear B).degree k (fun _ => 0) + 2*k^2*s := by
  cases k with
  | zero => simp [Steps.degree]
  | succ k =>
    have h : (delay s : Fin (k+1) → ℕ) ∘ Fin.succ = fun _ => 0 := by
      funext i
      simp [delay]
    rw [Steps.degree, h, no_gap_step, linear_cost, linear_cost]
    simp only [delay, Fin.val_zero, if_true]
    ring

theorem corner_transpose (hm : k ≤ m) (hn : k ≤ n) :
    corner Bᵀ hn hm = corner B hm hn := by
  rw [corner, corner, ← transpose_submatrix, det_transpose]

theorem borders_succ (hm : k+1 ≤ m) (hn : k+1 ≤ n) :
    borders B hm hn =
      borders B (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hn) *
      (corner B (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hn) *
        lower B hm (Nat.le_of_succ_le hn)) := by
  rw [borders, Fin.prod_univ_castSucc]
  rfl

theorem no_gap_factor (hm : k ≤ m) (hn : k ≤ n) :
    (linear B).factor k (fun _ => 0) hm hn = borders B hm hn := by
  induction k with
  | zero => simp [Steps.factor, borders]
  | succ k ih =>
    rw [Steps.factor, pow_zero, one_mul, borders_succ]
    change lower B hm (Nat.le_of_succ_le hn) *
      corner Bᵀ (Nat.le_of_succ_le hn) (Nat.le_of_succ_le hm) *
      (linear B).factor k (fun _ => 0) _ _ = _
    rw [corner_transpose, ih]
    ring

theorem delay_factor (s : ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    (linear B).factor k (delay s) hm hn = corner B hm hn ^ (2*s) * borders B hm hn := by
  cases k with
  | zero => simp [Steps.factor, borders, corner]
  | succ k =>
    have h : (delay s : Fin (k+1) → ℕ) ∘ Fin.succ = fun _ => 0 := by
      funext i
      simp [delay]
    rw [Steps.factor, h, ← no_gap_factor, Steps.factor, pow_zero, one_mul]
    have e : (linear B).stay hm hn = corner B hm hn ^ 2 := by
      change corner B hm hn * corner Bᵀ hn hm = _
      rw [corner_transpose, pow_two]
    rw [e, show delay s (0 : Fin (k+1)) = s from if_pos rfl, pow_mul]
    rfl

variable [NeZero m]

/-- Explicit shifted block. -/
def block (x : R) (k s : ℕ) : Matrix (Fin k) (Fin k) R :=
  of fun i j => ((band x B * (band x B)ᵀ) ^ (s+i.val+j.val)) 0 0

theorem delay_time (s : ℕ) (i : Fin k) : time (delay s) i = s + i.val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [time, Fin.sum_univ_succ]
    simp [delay, add_comm]

/-- Exact rectangular formula over any commutative ring, with a two-degree
gap after the candidate first coefficient. -/
theorem shifted_factorization (x : R) (s : ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    ∃ z : R, (block B x k s).det =
      x ^ (exponent k s) * (first B s hm hn + x^2*z) := by
  have e : block B x k s =
      hankel ((linear B).transfer x) (delay s) (fun _ => 0) := by
    ext i j
    simp only [block, of_apply, hankel, moment, delay_time, linear_transfer]
    have z : time (fun _ => 0) j = j.val := by simp [time]
    rw [z]
  have deg : (linear B).degree k (delay s) + (linear B).degree k (fun _ => 0) +
      2*base (linear B).a k = exponent k s := by
    have t := Nat.eq_div_of_mul_eq_left (by decide : 3 ≠ 0) (no_gap_degree B k)
    rw [delay_degree, exponent, ← t, show (linear B).a = id from rfl]
    ring
  have h := (linear B).hankel_term x (delay s) (fun _ => 0) hm hn
  rw [linear_rev, deg, delay_factor, no_gap_factor] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  rw [e, hz, first, pow_two (borders B hm hn), mul_assoc (corner B hm hn ^ (2*s))]

/-- Polynomial in an indeterminate, with constant original entries. -/
def polynomial (k s : ℕ) : R[X] :=
  (block (B.map Polynomial.C) Polynomial.X k s).det

omit [NeZero m] in
private theorem corner_map (hm : k ≤ m) (hn : k ≤ n) :
    corner (B.map Polynomial.C) hm hn = Polynomial.C (corner B hm hn) := by
  rw [corner, corner, RingHom.map_det]
  rfl

omit [NeZero m] in
private theorem lower_map (hm : k+1 ≤ m) (hn : k ≤ n) :
    lower (B.map Polynomial.C) hm hn = Polynomial.C (lower B hm hn) := by
  rw [lower, lower, RingHom.map_det]
  rfl

omit [NeZero m] in
private theorem first_map (s : ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    first (B.map Polynomial.C) s hm hn = Polynomial.C (first B s hm hn) := by
  simp only [first, borders, corner_map, lower_map, map_mul, map_pow, map_prod]

/-- The first possible coefficient, plus the vanishing statements on both sides. -/
theorem shifted_coefficients (s : ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    (∀ i < exponent k s, (polynomial B k s).coeff i = 0) ∧
    (polynomial B k s).coeff (exponent k s) = first B s hm hn ∧
    (polynomial B k s).coeff (exponent k s + 1) = 0 := by
  obtain ⟨z, hz⟩ := shifted_factorization (B.map Polynomial.C) Polynomial.X s hm hn
  rw [first_map] at hz
  unfold polynomial
  rw [hz]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [coeff_X_pow_mul', if_neg (not_le_of_gt hi)]
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']

omit [NeZero m] in
theorem first_pos {m n k : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (s : ℕ) (hm : k ≤ m) (hn : k ≤ n)
    (hc : ∀ r, ∀ (a : r ≤ m) (b : r ≤ n), 0 < corner C a b)
    (hl : ∀ r, ∀ (a : r+1 ≤ m) (b : r ≤ n), 0 < lower C a b) :
    0 < first C s hm hn := by
  apply mul_pos (pow_pos (hc k hm hn) _)
  apply pow_pos
  exact Finset.prod_pos fun i _ => mul_pos (hc _ _ _) (hl _ _ _)

end LinearGrades
end GradedWalk
