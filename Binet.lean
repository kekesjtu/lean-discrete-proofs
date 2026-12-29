import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Ring

/-!
The rectangular determinant identity used by the graded walk calculation.
We give a proof for finite ordinals over an arbitrary commutative ring.
The index order is part of the statement. This is classical Cauchy–Binet.
-/
set_option autoImplicit false
noncomputable section

namespace GradedWalk

open Matrix Finset Function Equiv
open scoped Classical

/-- An increasing choice of `k` indices in a universe of size `m`. -/
abbrev Pick (k m : ℕ) := {p : Fin k → Fin m // StrictMono p}

variable {k m : ℕ} {R : Type*} [CommRing R]

private theorem sort_strict {p : Fin k → Fin m} (hp : Injective p) :
    StrictMono (p ∘ Tuple.sort p) := by
  intro i j hij
  refine lt_of_le_of_ne (Tuple.monotone_sort p hij.le) ?_
  exact fun h => hij.ne ((hp.comp (Tuple.sort p).injective) h)

private theorem sorted_perm (p : Pick k m) (σ : Perm (Fin k)) :
    (p.val ∘ σ) ∘ Tuple.sort (p.val ∘ σ) = p.val := by
  rw [Tuple.comp_perm_comp_sort_eq_comp_sort,
    Tuple.sort_eq_refl_iff_monotone.mpr p.property.monotone]
  rfl

private theorem unpack_injective :
    Injective (fun u : Pick k m × Perm (Fin k) => u.1.val ∘ u.2) := by
  rintro ⟨p, σ⟩ ⟨q, τ⟩ (h : p.val ∘ σ = q.val ∘ τ)
  have eq : p = q := by
    apply Subtype.ext
    exact (sorted_perm p σ).symm.trans
      ((congrArg (fun f => f ∘ Tuple.sort f) h).trans (sorted_perm q τ))
  subst q
  have he : σ = τ := by
    apply Equiv.ext
    intro i
    exact p.property.injective (congrFun h i)
  rw [he]

private theorem sum_inj (g : (Fin k → Fin m) → R) :
    (∑ f : Fin k → Fin m with Injective f, g f) =
      ∑ p : Pick k m, ∑ σ : Perm (Fin k), g (p.val ∘ σ) := by
  rw [← Fintype.sum_prod_type']
  symm
  apply Finset.sum_bij (fun (u : Pick k m × Perm (Fin k)) _ => u.1.val ∘ u.2)
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _, u.1.property.injective.comp u.2.injective⟩
  · exact fun _ _ _ _ h => unpack_injective h
  · intro f hf
    refine ⟨(⟨f ∘ Tuple.sort f, sort_strict (mem_filter.mp hf).2⟩, (Tuple.sort f).symm),
      mem_univ _, ?_⟩
    funext i
    exact congrArg f ((Tuple.sort f).apply_symm_apply i)
  · intros
    rfl

/-- Cauchy–Binet with strictly increasing intermediate indices. -/
theorem binet (X : Matrix (Fin k) (Fin m) R) (Y : Matrix (Fin m) (Fin k) R) :
    (X * Y).det =
      ∑ p : Pick k m, (X.submatrix id p.val).det * (Y.submatrix p.val id).det := by
  let g : (Fin k → Fin m) → R := fun f =>
    (X.submatrix id f).det * ∏ i, Y (f i) i
  calc
    (X * Y).det = ∑ f : Fin k → Fin m, g f := by
      simp only [g, det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum,
        Fintype.piFinset_univ, submatrix_apply, id_eq, prod_mul_distrib, sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ f : Fin k → Fin m with Injective f, g f := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro f hf hn
      have h : ¬Injective f := fun hi => hn (mem_filter.mpr ⟨hf, hi⟩)
      obtain ⟨i, j, he, hd⟩ := not_injective_iff.mp h
      have hz : (X.submatrix id f).det = 0 := by
        apply det_zero_of_column_eq hd
        intro r
        simp only [submatrix_apply, he]
      simp only [g, hz, zero_mul]
    _ = _ := by
      rw [sum_inj]
      apply Finset.sum_congr rfl
      intro p _
      rw [det_apply' (Y.submatrix p.val id), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      have he : X.submatrix id (p.val ∘ σ) =
          (X.submatrix id p.val).submatrix id σ := rfl
      dsimp only [g]
      rw [he, det_permute']
      simp only [submatrix_apply, id_eq, Function.comp_apply]
      ring

end GradedWalk
