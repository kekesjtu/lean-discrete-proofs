import HigherBases
import Hypercombs
import Mathlib.Data.Fintype.Prod

/-!
The graph objective sums over the full finite vertex type. For partial
hypercombs, the number of edges is exactly the degree of the enumerator.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace SGraph
open W
variable {p n : ℕ}

def emptyEquiv (p : ℕ) : Unit ≃ W p 0 where
  toFun _ := nil
  invFun _ := ()
  left_inv _ := rfl
  right_inv w := by cases w; rfl

def prependEquiv (p n : ℕ) : Fin p × W p n ≃ W p (n+1) where
  toFun x := cons x.1 x.2
  invFun | cons i u => (i,u)
  left_inv _ := rfl
  right_inv w := by cases w; rfl

def wordFintype (p : ℕ) : (n : ℕ) → Fintype (W p n)
  | 0 => Fintype.ofEquiv Unit (emptyEquiv p)
  | n+1 => by
    letI := wordFintype p n
    exact Fintype.ofEquiv (Fin p × W p n) (prependEquiv p n)

instance : Fintype (W p n) := wordFintype p n

theorem card_words (p n : ℕ) : Fintype.card (W p n) = p^n := by
  induction n with
  | zero => rw [← Fintype.card_congr (emptyEquiv p)]; simp
  | succ n ih =>
    rw [← Fintype.card_congr (prependEquiv p n), Fintype.card_prod,
      Fintype.card_fin, ih, pow_succ, mul_comm]

theorem total_eq_sum (f : W p n → ℤ) : total f = ∑ w, f w := by
  induction n with
  | zero =>
    have he : (∑ _ : Unit, f nil) = ∑ w, f w :=
      Fintype.sum_equiv (emptyEquiv p) _ _ (fun _ => rfl)
    simpa [total] using he
  | succ n ih =>
    have he : (∑ u : Fin p × W p n, f (cons u.1 u.2)) = ∑ w, f w :=
      Fintype.sum_equiv (prependEquiv p n) _ _ (fun _ => rfl)
    rw [← he, Fintype.sum_prod_type, total]
    exact Finset.sum_congr rfl (fun i _ => ih (fun u => f (cons i u)))

theorem median_by_sum (hp : 4 ≤ p)
    (δ : W p (n+2) → W p (n+2) → ℤ)
    (hs : ∀ x y, Shortest x y (δ x y)) (i : Fin p) (u : W p (n+1)) :
    (∀ x, (∑ w, δ (cons i u) w) ≤ ∑ w, δ x w) ↔
      ∃ j : Fin p, i ≠ j ∧ u = corner j (n+1) := by
  have he : δ = d := by funext x y; exact distance_unique (hs x y)
  subst δ
  simp only [← total_eq_sum]
  exact classification hp i u
end SGraph

namespace CombProof
open Polynomial Finset Classical

/-- A positive tooth size contributes one edge. Zero means it is absent. -/
def present (a : ℕ) : ℕ := if 0 < a then 1 else 0

def teeth (a₀ : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => present a₀
  | (_, a) :: l => present a + teeth a₀ l

def edgeCount (a₀ : ℕ) (l : List (ℕ × ℕ)) := l.length + teeth a₀ l

lemma edgeCount_step (a₀ b a : ℕ) (l : List (ℕ × ℕ)) :
    edgeCount a₀ ((b,a)::l) = edgeCount a₀ l + 1 + present a := by
  simp only [edgeCount, List.length_cons, teeth]
  omega

lemma toothBound {a : ℕ} (s : Block a) (h : s.card ≤ 1) : s.card ≤ present a := by
  have hc := card_le_univ s
  rw [Fintype.card_fin] at hc
  unfold present
  split <;> omega

lemma canChoose (a : ℕ) : ∃ s : Block a, s.card = present a := by
  by_cases h : 0 < a
  · exact ⟨{⟨0,h⟩}, by simp [present,h]⟩
  · exact ⟨∅, by simp [present,h]⟩

/-- An unoccupied terminal vertex suffices for attaining the edge count.
Choose one private vertex in every present edge. -/
lemma choosePrivate (a₀ : ℕ) (l : List (ℕ × ℕ)) (hs : ∀ p ∈ l, 1 ≤ p.1) :
    ∃ u : (family a₀ l).Space, (family a₀ l).valid u ∧
      (family a₀ l).last u = false ∧ (family a₀ l).weight u = edgeCount a₀ l := by
  induction l with
  | nil =>
    obtain ⟨s,hs⟩ := canChoose a₀
    refine ⟨(false,s), ?_, rfl, ?_⟩
    · simp only [family,base,flag,hs,present]; split <;> omega
    · simp [family,base,flag,hs,edgeCount,teeth]
  | cons p l ih =>
    obtain ⟨b,a⟩ := p
    have hb : 1 ≤ b := hs (b,a) (by simp)
    obtain ⟨s,ht⟩ := canChoose a
    obtain ⟨u,hv,hl,hw⟩ := ih (fun p h => hs p (by simp [h]))
    let t : Block b := {⟨0,hb⟩}
    refine ⟨(false,s,t,u), ?_, rfl, ?_⟩
    · simp [family,extend,hv,hl,flag,t,ht,present]
      split <;> omega
    · simp only [family,extend,flag,t,card_singleton,ht,hw,edgeCount_step]
      omega

/-- At length zero a selected initial vertex may be isolated. Adding the
first spine edge accounts for it in the bound. -/
lemma selectionBound (a₀ : ℕ) (l : List (ℕ × ℕ)) (u : (family a₀ l).Space)
    (hv : (family a₀ l).valid u) :
    (family a₀ l).weight u ≤ edgeCount a₀ l + flag ((family a₀ l).last u) ∧
    (l ≠ [] → (family a₀ l).weight u ≤ edgeCount a₀ l) := by
  induction l with
  | nil =>
    simp only [family, base, edgeCount, teeth, List.length_nil] at hv ⊢
    have hc := toothBound u.2 (by omega)
    exact ⟨by omega, fun h => (h rfl).elim⟩
  | cons p l ih =>
    obtain ⟨b,a⟩ := p
    simp only [family, extend] at hv ⊢
    have ho := (ih u.2.2.2 hv.1).1
    have hc := toothBound u.2.1 (by omega)
    rw [edgeCount_step]
    constructor
    · omega
    · intro _; omega

theorem partial_degree (a₀ : ℕ) (l : List (ℕ × ℕ)) (hne : l ≠ [])
    (hs : ∀ p ∈ l, 1 ≤ p.1) :
    (enumerator (family a₀ l)).natDegree = edgeCount a₀ l := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hz : number (family a₀ l) k = 0 := by
      rw [number, Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
      intro u hu
      obtain ⟨_, hv, hw⟩ := mem_filter.mp hu
      have := (selectionBound a₀ l u hv).2 hne
      omega
    rw [enumerator_coeff,hz,Nat.cast_zero]
  · obtain ⟨u,hv,_,hw⟩ := choosePrivate a₀ l hs
    have hp : 0 < number (family a₀ l) (edgeCount a₀ l) :=
      Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _,hv,hw⟩⟩
    apply le_natDegree_of_ne_zero
    rw [enumerator_coeff]
    exact_mod_cast hp.ne'

/-- A nonempty spine, arbitrary missing teeth, and at least one private
vertex per spine edge. All interior ranks have strict inequalities. -/
theorem partial_statement (a₀ : ℕ) (l : List (ℕ × ℕ)) (hne : l ≠ [])
    (hs : ∀ p ∈ l, 1 ≤ p.1) :
    let G := family a₀ l
    let c := number G
    Sector (enumerator G) ∧ Unimodal c ∧
    (∀ k, 0 < c k ↔ k ≤ edgeCount a₀ l) ∧
    (∀ k, 1 ≤ k → k < edgeCount a₀ l → c (k-1) * c (k+1) < (c k)^2) := by
  have hl := partial_hypercomb a₀ l hs
  have hd := partial_degree a₀ l hne hs
  refine ⟨?_, unimodal_of_strict _ hl, ?_, ?_⟩
  · dsimp only
    rw [polynomial_formula]
    apply comb_sector (by positivity)
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    simp only
    exact ⟨by exact_mod_cast hs p hp, Nat.cast_nonneg _⟩
  · intro k
    rw [← hd]
    constructor
    · intro hp
      apply le_natDegree_of_ne_zero
      rw [enumerator_coeff]
      exact_mod_cast hp.ne'
    · intro hk
      have h := hl.1 k hk
      rw [enumerator_coeff] at h
      exact_mod_cast h
  · intro k hk ht
    have h := hl.2 k hk (by rw [hd]; exact ht)
    simp only [enumerator_coeff] at h
    exact_mod_cast h

end CombProof
end

#print axioms SGraph.median_by_sum
#print axioms CombProof.partial_degree
#print axioms CombProof.partial_statement
