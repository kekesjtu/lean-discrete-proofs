import InfiniteWalks
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# An infinite return series specified entirely by its input array

Nonnegative geometric decay after applying the grading implies convergence
of every fixed moment of the finite sections. The final theorem needs
no limit, rank or nonrecurrence hypothesis on the output sequence.
-/
set_option autoImplicit false
noncomputable section

namespace GradedWalk.Sections
open LinearGrades Matrix Filter Topology Finset Polynomial

variable {B : ℕ → ℕ → ℝ} {x M q : ℝ}

/-- One weighted step. -/
def edge (B : ℕ → ℕ → ℝ) (x : ℝ) (i j : ℕ) := x ^ (i+j+1) * B i j

/-- A checkable geometric envelope on the graded entries. -/
structure Envelope (B : ℕ → ℕ → ℝ) (x M q : ℝ) : Prop where
  scale : 0 ≤ M
  sign : 0 ≤ q
  small : q < 1
  entries : ∀ i j, 0 ≤ edge B x i j ∧ edge B x i j ≤ M * q ^ (i+j)

private def two (B : ℕ → ℕ → ℝ) (x : ℝ) (N i j : ℕ) : ℝ :=
  ∑ l : Fin (N+1), edge B x i l.val * edge B x j l.val

private def path (B : ℕ → ℕ → ℝ) (x : ℝ) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | r+1, i => ∑ j : Fin (N+1), two B x N i j.val * path B x N r j.val

private theorem path_matrix (B : ℕ → ℕ → ℝ) (x : ℝ) (N r : ℕ) (i : Fin (N+1)) :
    path B x N r i.val =
      ((band x (cut B (N+1)) * (band x (cut B (N+1)))ᵀ) ^ r) i 0 := by
  induction r generalizing i with
  | zero =>
    rw [path, pow_zero, Matrix.one_apply]
    have he : i.val = 0 ↔ i = 0 := ⟨fun hi => Fin.ext hi, fun hi => by rw [hi]; rfl⟩
    simp only [he]
  | succ r ih =>
    rw [path, pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih j]
    rfl

private theorem more {f g : ℕ → ℝ} (h : ∀ j, f j ≤ g j) (nn : ∀ j, 0 ≤ g j) (n : ℕ) :
    (∑ j : Fin n, f j.val) ≤ ∑ j : Fin (n+1), g j.val := by
  rw [Fin.sum_univ_castSucc]
  exact le_add_of_le_of_nonneg (sum_le_sum fun j _ => h j.val) (nn _)

namespace Envelope

variable (h : Envelope B x M q)
include h

private theorem nonneg (N i j : ℕ) : 0 ≤ two B x N i j :=
  sum_nonneg fun _ _ => mul_nonneg (h.entries _ _).1 (h.entries _ _).1

private theorem monotone (N i j : ℕ) : two B x N i j ≤ two B x (N+1) i j :=
  more (f := fun l => edge B x i l * edge B x j l)
    (g := fun l => edge B x i l * edge B x j l)
    (fun _ => le_rfl) (fun _ => mul_nonneg (h.entries _ _).1 (h.entries _ _).1) _

private theorem path_nonneg (N r i : ℕ) : 0 ≤ path B x N r i := by
  induction r generalizing i with
  | zero => rw [path]; split <;> simp
  | succ r ih =>
    rw [path]
    exact sum_nonneg fun j _ => mul_nonneg (h.nonneg _ _ _) (ih _)

private theorem path_mono (N r i : ℕ) : path B x N r i ≤ path B x (N+1) r i := by
  induction r generalizing i with
  | zero => simp [path]
  | succ r ih =>
    simp only [path]
    exact more (f := fun j => two B x N i j * path B x N r j)
      (g := fun j => two B x (N+1) i j * path B x (N+1) r j)
      (fun j => mul_le_mul (h.monotone _ _ _) (ih j) (h.path_nonneg _ _ _) (h.nonneg _ _ _))
      (fun j => mul_nonneg (h.nonneg _ _ _) (h.path_nonneg _ _ _)) _

private theorem geometric (N : ℕ) :
    (∑ i : Fin N, q^i.val) ≤ 1/(1-q) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => q^j), le_div_iff₀ (sub_pos.mpr h.small),
      geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg h.sign _)

private theorem upper (N i j : ℕ) :
    two B x N i j ≤ (M^2 * (1/(1-q))) * q^j := by
  have left (l : ℕ) : edge B x i l ≤ M * q^l := by
    refine (h.entries i l).2.trans (mul_le_mul_of_nonneg_left ?_ h.scale)
    rw [pow_add]
    exact mul_le_of_le_one_left (pow_nonneg h.sign _) (pow_le_one₀ h.sign h.small.le)
  have right (l : ℕ) : edge B x j l ≤ M * q^j := by
    refine (h.entries j l).2.trans (mul_le_mul_of_nonneg_left ?_ h.scale)
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg h.sign _) (pow_le_one₀ h.sign h.small.le)
  calc
    two B x N i j ≤ ∑ l : Fin (N+1), (M^2*q^j)*q^l.val := by
      apply sum_le_sum
      intro l _
      apply (mul_le_mul (left l) (right l) (h.entries _ _).1
        (mul_nonneg h.scale (pow_nonneg h.sign _))).trans
      exact le_of_eq (by ring)
    _ = (M^2*q^j) * ∑ l : Fin (N+1), q^l.val := (Finset.mul_sum _ _ _).symm
    _ ≤ (M^2*q^j)*(1/(1-q)) :=
      mul_le_mul_of_nonneg_left (h.geometric _) (mul_nonneg (sq_nonneg _) (pow_nonneg h.sign _))
    _ = _ := by ring

private theorem path_upper (N r i : ℕ) :
    path B x N r i ≤ (M^2 * (1/(1-q)) * (1/(1-q))) ^ r := by
  let U := M^2 * (1/(1-q))
  let G := 1/(1-q)
  have ng : 0 ≤ G := (one_div_pos.mpr (sub_pos.mpr h.small)).le
  have nu : 0 ≤ U := mul_nonneg (sq_nonneg _) ng
  change _ ≤ (U*G)^r
  induction r generalizing i with
  | zero => rw [path, pow_zero]; split <;> simp
  | succ r ih =>
    calc
      path B x N (r+1) i ≤ ∑ j : Fin (N+1), (U * (U*G)^r) * q^j.val := by
        rw [path]
        apply sum_le_sum
        intro j _
        have hh : two B x N i j.val ≤ U*q^j.val := h.upper _ _ _
        apply (mul_le_mul hh (ih j.val) (h.path_nonneg _ _ _)
          (mul_nonneg nu (pow_nonneg h.sign _))).trans
        exact le_of_eq (by ring)
      _ = U * (U*G)^r * ∑ j : Fin (N+1), q^j.val := (Finset.mul_sum _ _ _).symm
      _ ≤ U * (U*G)^r * G := mul_le_mul_of_nonneg_left (h.geometric _)
        (mul_nonneg nu (pow_nonneg (mul_nonneg nu ng) _))
      _ = _ := by rw [pow_succ]; ring

end Envelope

/-- The canonical scalar series uses the supremum over all finite sections. -/
def returns (B : ℕ → ℕ → ℝ) (x : ℝ) (r : ℕ) : ℝ := ⨆ N, walkMoment B x N r

theorem moments_converge (h : Envelope B x M q) (r : ℕ) :
    Tendsto (fun N => walkMoment B x N r) atTop (𝓝 (returns B x r)) := by
  have e (N : ℕ) : walkMoment B x N r = path B x N r 0 :=
    (path_matrix B x N r 0).symm
  apply tendsto_atTop_ciSup
  · apply monotone_nat_of_le_succ
    intro N
    simp only [e]
    exact h.path_mono N r 0
  · refine ⟨(M^2 * (1/(1-q)) * (1/(1-q))) ^ r, ?_⟩
    rintro _ ⟨N, rfl⟩
    simp only [e]
    exact h.path_upper _ _ _

/-- Nonrationality derived only from conditions on the unscaled minors and
the size and sign of the scaled entries. -/
theorem return_series_nonrational (hb : Admissible B) (hx : 0 < x)
    (h : Envelope B x M q) (P Q : ℝ[X]) (hq : Q ≠ 0) :
    (Q : PowerSeries ℝ) * PowerSeries.mk (returns B x) ≠ (P : PowerSeries ℝ) :=
  nonrational hb hx (moments_converge h) P Q hq

end GradedWalk.Sections
