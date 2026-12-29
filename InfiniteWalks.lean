import PositiveWalks
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Nonrecurrence in the limit of finite sections

The entries of the infinite input array are fixed. Only pointwise convergence
of the finite return moments is assumed. No operator is constructed in Lean.
-/
set_option autoImplicit false
noncomputable section

namespace GradedWalk
namespace Sections
open LinearGrades Matrix Filter Topology

variable {B : ℕ → ℕ → ℝ} {x : ℝ} {μ : ℕ → ℝ}

/-- Initial square section. -/
def cut (B : ℕ → ℕ → ℝ) (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  of fun i j => B i.val j.val

/-- Return after `j` steps using indices from `0` through `N`. -/
def walkMoment (B : ℕ → ℕ → ℝ) (x : ℝ) (N j : ℕ) : ℝ :=
  let H := band x (cut B (N+1))
  ((H * Hᵀ) ^ j) 0 0

/-- A shifted Hankel block of a scalar sequence. -/
def patch (μ : ℕ → ℝ) (k s : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  of fun i j => μ (s + i.val + j.val)

/-- This scalar depends on no row or column beyond the first `k`. -/
def floorTerm (B : ℕ → ℕ → ℝ) (x : ℝ) (k s : ℕ) : ℝ :=
  x ^ exponent k s * first (cut B k) s (le_refl k) (le_refl k)

/-- The sign hypotheses mention only ordinary minors of the input array. -/
structure Admissible (B : ℕ → ℕ → ℝ) : Prop where
  tn : ∀ r, TN (cut B r)
  main : ∀ r, 0 < (cut B r).det
  next : ∀ r, 0 < (cut (fun i j => B (i+1) j) r).det

theorem floor_positive (hb : Admissible B) (hx : 0 < x) (k s : ℕ) :
    0 < floorTerm B x k s := by
  apply mul_pos (pow_pos hx _)
  apply first_pos
  · intro r _ _
    exact hb.main r
  · intro r _ _
    exact hb.next r

theorem finite_bound (ht : ∀ r, TN (cut B r)) (hx : 0 ≤ x) (k s N : ℕ) (h : k ≤ N+1) :
    floorTerm B x k s ≤ (patch (walkMoment B x N) k s).det := by
  exact block_bound (ht (N+1)) hx s h h

/-- Pointwise convergence of moments preserves this explicit, strictly local bound. -/
theorem limit_bound (ht : ∀ r, TN (cut B r)) (hx : 0 ≤ x)
    (hlim : ∀ j, Tendsto (fun N => walkMoment B x N j) atTop (𝓝 (μ j)))
    (k s : ℕ) :
    floorTerm B x k s ≤ (patch μ k s).det := by
  have hp : Tendsto (fun N => patch (walkMoment B x N) k s) atTop (𝓝 (patch μ k s)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact hlim _
  have hd : Continuous (fun Z : Matrix (Fin k) (Fin k) ℝ => Z.det) :=
    continuous_id.matrix_det
  have hc : Tendsto (fun N => (patch (walkMoment B x N) k s).det) atTop
      (𝓝 (patch μ k s).det) := (hd.tendsto _).comp hp
  apply ge_of_tendsto hc
  filter_upwards [eventually_ge_atTop k] with N hN
  exact finite_bound ht hx k s N (hN.trans (Nat.le_succ _))

theorem strict_blocks (hb : Admissible B) (hx : 0 < x)
    (hlim : ∀ j, Tendsto (fun N => walkMoment B x N j) atTop (𝓝 (μ j)))
    (k s : ℕ) : 0 < (patch μ k s).det :=
  (floor_positive hb hx k s).trans_le (limit_bound hb.tn hx.le hlim k s)

/-- A nonzero finite filter cannot annihilate even the first `k` consecutive
samples after an arbitrary delay, where `k` is the filter length. -/
theorem no_window (hb : Admissible B) (hx : 0 < x)
    (hlim : ∀ j, Tendsto (fun N => walkMoment B x N j) atTop (𝓝 (μ j)))
    (k s : ℕ) (v : Fin k → ℝ) (hv : v ≠ 0) :
    ∃ i : Fin k, ∑ j : Fin k, μ (s+i.val+j.val) * v j ≠ 0 := by
  by_contra h
  apply (strict_blocks hb hx hlim k s).ne'
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  funext i
  exact not_ne_iff.mp fun hg => h ⟨i, hg⟩

theorem no_eventual_recurrence (hb : Admissible B) (hx : 0 < x)
    (hlim : ∀ j, Tendsto (fun N => walkMoment B x N j) atTop (𝓝 (μ j)))
    (k s : ℕ) (v : Fin k → ℝ) (hv : v ≠ 0) :
    ¬ ∀ p ≥ s, ∑ j : Fin k, μ (p+j.val) * v j = 0 := by
  intro he
  obtain ⟨i, hi⟩ := no_window hb hx hlim k s v hv
  exact hi (he (s+i.val) (Nat.le_add_right _ _))

open Polynomial Finset

/-- Clearing any nonzero polynomial denominator fails. This formulation
also allows a denominator whose constant coefficient vanishes. -/
theorem nonrational (hb : Admissible B) (hx : 0 < x)
    (hlim : ∀ j, Tendsto (fun N => walkMoment B x N j) atTop (𝓝 (μ j)))
    (P Q : ℝ[X]) (hq : Q ≠ 0) :
    (Q : PowerSeries ℝ) * PowerSeries.mk μ ≠ (P : PowerSeries ℝ) := by
  intro he
  let d := Q.natDegree
  let v : Fin (d+1) → ℝ := fun j => Q.coeff (d-j.val)
  have hv : v ≠ 0 := by
    intro h
    have hz : Q.leadingCoeff = 0 := by
      simpa [v, d, coeff_natDegree] using congrFun h 0
    exact (leadingCoeff_ne_zero.mpr hq) hz
  apply no_eventual_recurrence hb hx hlim (d+1) (P.natDegree+1) v hv
  intro p hp
  have h := congrArg (PowerSeries.coeff ℝ (p+d)) he
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega)] at h
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk] at h
  let f := fun j => Q.coeff j * μ (p+d-j)
  have hshort : ∑ j ∈ range (d+1), f j = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.range_mono
      (by omega : d+1 ≤ (p+d).succ)) ?_) h
    intro j _ hj
    have hl : Q.natDegree < j := by
      rw [mem_range] at hj
      unfold d at hj
      omega
    simp [f, coeff_eq_zero_of_natDegree_lt hl]
  rw [← Finset.sum_range_reflect f (d+1)] at hshort
  rw [Fin.sum_univ_eq_sum_range (fun j => μ (p+j) * Q.coeff (d-j)) (d+1)]
  refine Eq.trans (Finset.sum_congr rfl ?_) hshort
  intro j hj
  have hj' := mem_range.mp hj
  simp only [f, Nat.add_sub_cancel]
  rw [show p+d-(d-j) = p+j by omega, mul_comm]

end Sections
end GradedWalk
