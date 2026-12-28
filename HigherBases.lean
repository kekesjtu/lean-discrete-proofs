import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sets

/-!
# Medians of the uncontracted Sierpiński graph for every base p >= 4
Lean 4.19.0 / mathlib v4.19.0. See SGraph.graph_statement,
SGraph.classification and SGraph.minimum. Distance is justified by edge walks,
and total is the sum over all words with each first letter counted once.

-/

/-! ## PGBase -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SGraph
open Finset hiding cons
inductive W (p : ℕ) : Nat → Type where
  | nil : W p 0
  | cons {n : Nat} (i : Fin p) (u : W p n) : W p (n+1)
open W
variable {p : ℕ}

def corner (i : Fin p) : (n : Nat) → W p n
  | 0 => nil
  | n+1 => cons i (corner i n)

def size : Nat → Int
  | 0 => 0
  | n+1 => 2 * size n + 1

theorem size_nonneg (n : Nat) : 0 ≤ size n := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih => rw [size]; omega

theorem size_pos (n : Nat) : 0 < size (n+1) := by
  have := size_nonneg n
  rw [size]; omega

def h (r : Fin p) : {n : Nat} → W p n → Int
  | 0, nil => 0
  | n+1, cons i u => (if i = r then size n + 1 else 0) + h r u

variable {n : Nat} {i j k : Fin p}
@[simp] theorem h_self (i : Fin p) (u : W p n) :
    h i (cons i u) = size n + 1 + h i u := by simp [h]
theorem h_ne (e : i ≠ j) (u : W p n) :
    h j (cons i u) = h j u := by simp only [h, if_neg e, Int.zero_add]
theorem hb (r : Fin p) (w : W p n) : 0 ≤ h r w ∧ h r w ≤ size n := by
  induction w with
  | nil => simp [h, size]
  | @cons n i u ih =>
    have := size_nonneg n
    rw [h, size]
    split <;> omega

@[simp] theorem hc (i : Fin p) (n : Nat) : h i (corner i n) = size n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [corner, h_self, ih, size]; omega
theorem hc_ne (e : i ≠ j) (n : Nat) : h j (corner i n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [corner, h_ne e, ih]

theorem h_full (r : Fin p) (w : W p n) : h r w = size n ↔ w = corner r n := by
  constructor
  · induction w with
    | nil => intro; rfl
    | @cons n i u ih =>
      intro hv
      have := hb r u
      have := size_nonneg n
      by_cases he : i = r
      · subst i
        rw [h_self, size] at hv
        rw [corner, ih (by omega)]
      · rw [h_ne he, size] at hv; omega
  · intro he; rw [he, hc]


theorem hsum (u : W p n) : ∑ i, h i u = size n := by
  induction u with
  | nil => simp [h,size]
  | cons i u ih =>
    simp only [h,Finset.sum_add_distrib, ih, Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [size]; omega

theorem hpair (e : i ≠ j) (u : W p n) : h i u + h j u ≤ size n := by
  induction u with
  | nil => simp [h,size]
  | @cons n l u ih =>
    have := size_nonneg n
    rw [h,h,size]
    split_ifs <;> omega

/-- Edges of the graph. The constructor bridge adds one edge for every pair
of different top-level copies. lift inserts the edges inside each copy. -/
inductive Adj {p : ℕ} : {n : Nat} → W p n → W p n → Prop where
  | lift {n : Nat} (i : Fin p) {u v : W p n} (e : Adj u v) : Adj (cons i u) (cons i v)
  | bridge (n : Nat) {i j : Fin p} (ne : i ≠ j) :
      Adj (cons i (corner j n)) (cons j (corner i n))

theorem Adj.symm {u v : W p n} (e : Adj u v) : Adj v u := by
  induction e with
  | lift r _ ih => exact .lift r ih
  | bridge m ne => exact .bridge m (Ne.symm ne)

theorem Adj.coord {u v : W p n} (e : Adj u v) (r : Fin p) :
    h r u ≤ h r v + 1 ∧ h r v ≤ h r u + 1 := by
  induction e with
  | lift l _ ih => rw [h,h]; omega
  | @bridge m i j ne =>
    by_cases l : i = r
    · subst r
      rw [h_self,h_ne (Ne.symm ne),hc,hc_ne (Ne.symm ne)]; omega
    by_cases l' : j = r
    · subst r
      rw [h_ne ne, h_self, hc, hc_ne ne]; omega
    rw [h_ne l, h_ne l', hc_ne l', hc_ne l]; omega

/-- Inductive witness for a walk with a given edge count. -/
inductive Walk {n : Nat} (x : W p n) : W p n → Int → Prop where
  | empty : Walk x x 0
  | step {u v : W p n} {l : Int} (w : Walk x u l) (a : Adj u v) : Walk x v (l+1)

theorem Walk.join {x y z : W p n} {s t : Int} (f : Walk x y s) (g : Walk y z t) :
    Walk x z (s+t) := by
  induction g with
  | empty => simpa using f
  | step _ e ih => rw [← Int.add_assoc]; exact ih.step e

theorem Walk.pre {x y : W p n} {s : Int} (f : Walk x y s) (r : Fin p) :
    Walk (cons r x) (cons r y) s := by
  induction f with
  | empty => exact .empty
  | step _ e ih => exact ih.step (.lift r e)

theorem Walk.rev {x y : W p n} {s : Int} (f : Walk x y s) :
    Walk y x s := by
  induction f with
  | empty => exact .empty
  | @step u v l _ e ih =>
    have h1 : Walk v u (0+1) := Walk.empty.step e.symm
    rw [show l+1 = 0+1+l by omega]
    exact h1.join ih
end SGraph

/-! ## PGDist -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SGraph
open Finset hiding cons
open W
variable {p n : ℕ} {i j k : Fin p}

def save (i j : Fin p) (u v : W p n) (k : Fin p) : ℤ :=
  max 0 (h k u - h j u + (h k v - h i v) - (size n+1))

def direct (i j : Fin p) (u v : W p n) := 2 * size n + 1 - h j u - h i v
def via (k : Fin p) (u v : W p n) := 3 * size n + 2 - h k u - h k v

def d : {n : Nat} → W p n → W p n → Int
  | 0, nil, nil => 0
  | _+1, cons i u, cons j v =>
    if i = j then d u v
    else direct i j u v - ∑ k, save i j u v k

@[simp] theorem d_same (r : Fin p) (u v : W p n) :
    d (cons r u) (cons r v) = d u v := by simp [d]
theorem d_diff (e : i ≠ j) (u v : W p n) :
    d (cons i u) (cons j v) = direct i j u v - ∑ k, save i j u v k := by
  rw [d, if_neg e]

theorem saved (i j : Fin p) (u v : W p n) (k : Fin p) :
    save i j u v k = max 0 (direct i j u v - via k u v) := by
  unfold save direct via
  omega

theorem head_ne (i j : Fin p) (u v : W p n) (k : Fin p)
    (hp : via k u v < direct i j u v) : i ≠ k ∧ k ≠ j := by
  have a1 := hb k u
  have a2 := hb k v
  have a3 := hb j u
  have a4 := hb i v
  unfold via direct at hp
  constructor
  · intro h; subst k; omega
  · intro h; subst k; omega

theorem routes (e : i ≠ j) (u v : W p n) :
    d (cons i u) (cons j v) = direct i j u v ∨
    ∃ k, i ≠ k ∧ k ≠ j ∧ d (cons i u) (cons j v) = via k u v := by
  rw [d_diff e]
  by_cases ex : ∃ k, via k u v < direct i j u v
  · obtain ⟨k,hk⟩ := ex
    have ne := head_ne i j u v k hk
    refine Or.inr ⟨k,ne.1,ne.2,?_⟩
    rw [sum_eq_single k]
    · rw [saved]; omega
    · intro l _ nl
      have hu := hpair nl u
      have hv := hpair nl v
      have a1 := hb j u
      have a2 := hb i v
      rw [saved]
      unfold via direct at *
      omega
    · simp
  · left
    have h (k : Fin p) : save i j u v k = 0 := by
      have := not_lt.mp (show ¬via k u v < direct i j u v from fun hv => ex ⟨k,hv⟩)
      rw [saved]; omega
    simp [h]

theorem d_direct (e : i ≠ j) (u v : W p n) : d (cons i u) (cons j v) ≤ direct i j u v := by
  rw [d_diff e]
  apply sub_le_self
  exact sum_nonneg fun _ _ => le_max_left _ _

theorem d_via (e : i ≠ j) (u v : W p n) (k : Fin p) :
    d (cons i u) (cons j v) ≤ via k u v := by
  have h : save i j u v k ≤ ∑ l, save i j u v l :=
    single_le_sum (f:=save i j u v) (fun _ _ => le_max_left _ _) (mem_univ _)
  rw [saved] at h
  rw [d_diff e]
  omega

@[simp] theorem d_self (u : W p n) : d u u = 0 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => rw [d_same, ih]

theorem d_corner (r : Fin p) (u : W p n) : d u (corner r n) = size n - h r u := by
  induction u with
  | nil => rfl
  | @cons n i u ih =>
    by_cases e : i = r
    · subst r; rw [corner,d_same,ih,h_self,size]; omega
    rw [corner,h_ne e,size]
    rcases routes e u (corner r n) with hd|⟨k,_,kr,hd⟩
    · rw [hd,direct,hc_ne (Ne.symm e)]; omega
    · have hl := d_direct e u (corner r n)
      rw [hd,direct,via,hc_ne (Ne.symm kr),hc_ne (Ne.symm e)] at hl
      have := hb k u; have := hb r u; omega

theorem d_cross (e : i ≠ j) (u : W p n) :
    d (cons i u) (cons j (corner i n)) = size n + 1 - h j u := by
  rcases routes e u (corner i n) with hd|⟨k,ik,_,hd⟩
  · rw [hd,direct,hc]; omega
  · have hl := d_direct e u (corner i n)
    rw [hd,direct,via,hc_ne ik,hc] at hl
    have := hb k u; have := hb j u; omega

theorem d_other (ij : i ≠ j) (ik : i ≠ k) (u : W p n) :
    d (cons i u) (cons j (corner k n)) =
      min (2*size n+1-h j u) (2*size n+2-h k u) := by
  have hl := d_direct ij u (corner k n)
  have hu := d_via ij u (corner k n) k
  rw [direct,hc_ne (Ne.symm ik)] at hl
  rw [via,hc] at hu
  rcases routes ij u (corner k n) with hd|⟨l,_,_,hd⟩
  · rw [direct,hc_ne (Ne.symm ik)] at hd; omega
  · by_cases e : k=l
    · subst l; rw [via,hc] at hd; omega
    rw [via,hc_ne e] at hd
    have := hb l u; have := hb j u; omega

theorem d_edge {y z : W p n} (e : Adj y z) (x : W p n) : d x z ≤ d x y + 1 := by
  induction e with
  | @lift n j y z e ih =>
    cases x with
    | cons i u =>
      by_cases f : i = j
      · subst j; rw [d_same,d_same]; exact ih u
      rcases routes f u y with hr|⟨k,_,_,hr⟩
      · have := e.coord i
        have le := d_direct f u z
        unfold direct at hr le; omega
      · have := e.coord k
        have le := d_via f u z k
        unfold via at hr le; omega
  | @bridge n j k ne =>
    cases x with
    | cons i u =>
      by_cases a : i = j
      · subst i; rw [d_same,d_corner,d_cross ne]; omega
      by_cases b : i = k
      · subst i; rw [d_same,d_corner,d_cross (Ne.symm ne)]; omega
      rw [d_other a b,d_other b a]; omega

theorem Walk.lower {x y : W p n} {l : Int} (w : Walk x y l) : d x y ≤ l := by
  induction w with
  | empty => rw [d_self]
  | step _ a ih => have e := d_edge a x; omega

theorem d_walk (x y : W p n) : Walk x y (d x y) := by
  induction n with
  | zero => cases x; cases y; exact .empty
  | succ n ih =>
    cases x with
    | cons i u =>
      cases y with
      | cons j v =>
        by_cases e : i = j
        · subst j
          rw [d_same]
          exact (ih u v).pre i
        have fromU (r : Fin p) : Walk u (corner r n) (size n - h r u) := by
          rw [← d_corner]; exact ih u _
        have toV (r : Fin p) : Walk (corner r n) v (size n - h r v) := by
          rw [← d_corner]; exact (ih v _).rev
        have middle : Walk (corner i n) (corner j n) (size n) := by
          have g := ih (corner i n) (corner j n)
          rw [d_corner, hc_ne e, Int.sub_zero] at g
          exact g
        rcases routes e u v with hr | ⟨k,ik,kj,hr⟩
        · have path := (((fromU j).pre i).step (.bridge n e)).join ((toV i).pre j)
          rw [hr,direct,show 2 * size n + 1 - h j u - h i v =
             size n - h j u + 1 + (size n - h i v) by omega]
          exact path
        · have s := ((fromU k).pre i).step (.bridge n ik)
          have s' := (s.join (middle.pre k)).step (.bridge n kj)
          have path := s'.join ((toV k).pre j)
          rw [hr,via,show 3 * size n + 2 - h k u - h k v =
             size n - h k u + 1 + size n + 1 + (size n - h k v) by omega]
          exact path

def Shortest (x y : W p n) (l : Int) : Prop :=
  Walk x y l ∧ ∀ s, Walk x y s → l ≤ s

theorem d_shortest (x y : W p n) : Shortest x y (d x y) :=
  ⟨d_walk x y, fun _ w => w.lower⟩

theorem distance_unique {x y : W p n} {l : Int} (hl : Shortest x y l) : l = d x y :=
  Int.le_antisymm (hl.2 _ (d_walk x y)) hl.1.lower
end SGraph

/-! ## PGQ -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SGraph
open Finset hiding cons

def cnt (p n : ℕ) : ℤ := (p:ℤ)^n

def cost (p : ℕ) : ℕ → ℤ → ℤ
  | 0, t => max 0 (t-1)
  | m+1, t => cost p m t + (p-2:ℤ) * cost p m (t-(size m+1))
      + cost p m (t-2*(size m+1))

variable {p n : ℕ}
theorem cnt_step (p n : ℕ) : cnt p (n+1) = p * cnt p n := by
  unfold cnt; rw [pow_succ]; ring

theorem cnt_pos (hp : 4 ≤ p) (n : ℕ) : 0 < cnt p n :=
  pow_pos (by omega : (0:ℤ) < p) _

theorem cz (p n : ℕ) {x : ℤ} (e : x ≤ 1) : cost p n x = 0 := by
  induction n generalizing x with
  | zero => rw [cost]; omega
  | succ n ih =>
    have h := size_nonneg n
    rw [cost,ih e,ih (x:=x-(size n+1)) (by omega),ih (x:=x-2*(size n+1)) (by omega)]
    simp

theorem low {x : ℤ} (p : ℕ) (e : x ≤ size n+1) : cost p (n+1) x = cost p n x := by
  have := size_nonneg n
  rw [cost,cz p n (x:=x-(size n+1)) (by omega),cz p n (x:=x-2*(size n+1)) (by omega)]
  simp

theorem cm (hp : 4 ≤ p) (n : ℕ) {x y : ℤ} (h : x ≤ y) :
    cost p n x ≤ cost p n y := by
  induction n generalizing x y with
  | zero => rw [cost,cost]; omega
  | succ n ih =>
    simp only [cost]
    exact add_le_add (add_le_add (ih h)
       (mul_le_mul_of_nonneg_left (ih (by omega)) (by omega))) (ih (by omega))

theorem cn (hp : 4 ≤ p) (n : ℕ) (x : ℤ) : 0 ≤ cost p n x := by
  by_cases h : x ≤ 1
  · rw [cz _ _ h]
  have h' := cm hp n (x:=1) (y:=x) (by omega)
  rw [cz p n (by decide : (1:ℤ) ≤ 1)] at h'; exact h'

theorem cp (hp : 4 ≤ p) (n : ℕ) {x : ℤ} (h : 1 < x) : 0 < cost p n x := by
  induction n with
  | zero => rw [cost]; omega
  | succ n ih =>
    rw [cost]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg ih (mul_nonneg (by omega) (cn hp n _))) (cn hp n _)

/-- Discrete four-point convexity, invariant under arbitrary translations. -/
theorem convex (hp : 4 ≤ p) (n : ℕ) {a x y b : ℤ}
    (h : x+y=a+b) (l : a ≤ x) (r : a ≤ y) :
    cost p n x + cost p n y ≤ cost p n a + cost p n b := by
  induction n generalizing a x y b with
  | zero => simp only [cost]; omega
  | succ n ih =>
    have shift (z : ℤ) : cost p n (x-z) + cost p n (y-z) ≤
        cost p n (a-z) + cost p n (b-z) := ih (by omega) (by omega) (by omega)
    have h1 := mul_le_mul_of_nonneg_left (shift (size n+1)) (by omega : 0 ≤ (p:ℤ)-2)
    simp only [cost]
    linarith only [ih h l r,h1,shift (2*(size n+1))]

theorem strict_sub (hp : 4 ≤ p) (n : ℕ) {x y : ℤ} (hx : 0 < x) (hy : 0 < y) :
    cost p n x + cost p n y < cost p n (x+y) := by
  induction n with
  | zero => simp only [cost]; omega
  | succ n ih =>
    have s (z : ℤ) (hz : 0 ≤ z) :
        cost p n (x-z) + cost p n (y-z) ≤ cost p n (x+y-z) := by
      have k := convex hp n (x:=x-z) (y:=y-z) (a:= -z) (b:=x+y-z)
        (by omega) (by omega) (by omega)
      rw [cz p n (x:= -z) (by omega),zero_add] at k; exact k
    have nn := size_nonneg n
    have h := mul_le_mul_of_nonneg_left (s (size n+1) (by omega)) (by omega : 0 ≤ (p:ℤ)-2)
    simp only [cost]
    linarith only [ih,h,s (2*(size n+1)) (by omega)]

theorem subcost (hp : 4 ≤ p) (n : ℕ) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cost p n x + cost p n y ≤ cost p n (x+y) := by
  have h := convex hp n (a:=0) (b:=x+y) (by omega) hx hy
  rw [cz p n (by decide : (0:ℤ) ≤ 1),zero_add] at h; exact h

lemma reflection (p n : ℕ) (x : ℤ) :
    cost p n (size n+1+x) = cnt p n * x + cost p n (size n+1-x) := by
  induction n generalizing x with
  | zero => simp only [size,cost,cnt,pow_zero,one_mul]; omega
  | succ n ih =>
    let m := size n+1
    have h1 := ih (x+m)
    have h2 := ih (x-m)
    have h3 := congrArg ((↑p-2:ℤ) * ·) (ih x)
    simp only [cost, size, cnt_step]
    rw [show 2*size n+1+1+x=size n+1+(x+m) by unfold m; omega,
        show size n+1+(x+m)-(size n+1) = size n+1+x by unfold m; omega,
        show size n+1+(x+m)-2*(size n+1) = size n+1+(x-m) by unfold m; omega,
        show 2*size n+1+1-x=size n+1-(x-m) by unfold m; omega,
        show size n+1-(x-m)-(size n+1) = size n+1-x by unfold m; omega,
        show size n+1-(x-m)-2*(size n+1) = size n+1-(x+m) by unfold m; omega]
    linear_combination h1+h2+h3

lemma high (p : ℕ) {x : ℤ} (h : x ≤ size n + 1) :
    cost p (n+1) (size n+1+x) =
      cnt p n*x + cost p n (size n+1-x) + (p-2:ℤ)*cost p n x := by
  rw [cost, reflection,cz p n (x:=size n+1+x-2*(size n+1)) (by omega),
      show size n+1+x-(size n+1) = x by omega,add_zero]

lemma cost_top (p n : ℕ) :
    cost p (n+1) (size (n+1)) = cnt p n * size n + (p-2:ℤ)*cost p n (size n) := by
  rw [size,show 2*size n+1 = size n+1+size n by omega,high p (by omega),
      cz p n (x:=size n+1-size n) (by omega),add_zero]

theorem lip (hp : 4 ≤ p) (n : ℕ) {x y : ℤ} (xy : x ≤ y) (hy : y ≤ size n+1) :
    2*(cost p n y - cost p n x) ≤ cnt p n * (y-x) := by
  have hi := convex hp n (a:=x) (x:=y) (y:=size n+1+(size n+1-y))
    (b:=size n+1+(size n+1-x)) (by omega) xy (by omega)
  rw [reflection, reflection p n (size n+1-x),
      show size n+1-(size n+1-x)=x by omega,show size n+1-(size n+1-y)=y by omega] at hi
  linarith only [hi]




lemma top_bound (hp : 4 ≤ p) (n : ℕ) :
    (p+2:ℤ) * cost p (n+1) (size (n+1)) ≤ cnt p (n+1) * (size (n+1)-1) := by
  induction n with
  | zero =>
    have h : size 1 = 1 := by decide
    rw [h, cz p 1 (by decide : (1:ℤ) ≤ 1)]
    simp
  | succ n ih =>
    have t := mul_le_mul_of_nonneg_left ih (show 0 ≤ (p:ℤ)-2 by omega)
    have k := mul_nonneg (show 0 ≤ (p:ℤ)-2 by omega) (cnt_pos hp (n+1)).le
    rw [cost_top, cnt_step p (n+1), show size (n+1+1)=2*size (n+1)+1 from rfl]
    linarith only [t,k]

/-- A discrete convex function cannot have a strict maximum over both endpoints. -/
lemma no_peak (f : ℤ → ℤ) (hf : ∀ t, 2*f t ≤ f (t-1)+f (t+1))
    (h1 : f 1 ≤ 0) {x y : ℤ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : f y ≤ 0) :
    f x ≤ 0 := by
  have mon (t : ℤ) (ht : 1 ≤ t) (hpos : 0 < f t) : f t ≤ f (t+1) := by
    suffices ∀ k : ℕ, ∀ a : ℤ, a = 1+k → 0 < f a → f a ≤ f (a+1) by
      exact this (t-1).toNat t (by omega) hpos
    intro k
    induction k with
    | zero =>
      intro a e hh
      rw [show a = 1 by omega] at hh; omega
    | succ k ih =>
      intro a e ha
      have he : f (a-1) ≤ f a := by
        by_cases h : 0 < f (a-1)
        · have := ih (a-1) (by omega) h
          rwa [show a-1+1=a by omega] at this
        · omega
      have := hf a; omega
  apply le_of_not_gt
  intro notle
  have pos (k : ℕ) : 0 < f (x + k) := by
    induction k with
    | zero => simpa using notle
    | succ k ih =>
      have h := mon (x+k) (by omega) ih
      rw [Nat.cast_succ, ← add_assoc]
      omega
  have h := pos (y-x).toNat
  rw [show x+((y-x).toNat:ℤ) = y by omega] at h; omega

theorem chord (hp : 4 ≤ p) (n : ℕ) {t : ℤ} (lo : 1 ≤ t) (hi : t ≤ size n) :
    (p+2:ℤ)*cost p n t ≤ cnt p n * (t-1) := by
  cases n with
  | zero => rw [size] at hi; omega
  | succ n =>
    let f (x : ℤ) := (p+2:ℤ)*cost p (n+1) x - cnt p (n+1)*(x-1)
    have hf (x : ℤ) : 2*f x ≤ f (x-1)+f (x+1) := by
      have h := convex hp (n+1) (a:=x-1) (b:=x+1) (x:=x) (y:=x)
        (by omega) (by omega) (by omega)
      have e := mul_le_mul_of_nonneg_left h (by omega : 0 ≤ (p:ℤ)+2)
      unfold f; linarith only [e]
    have one : f 1 ≤ 0 := by simp [f,cz p (n+1) (by decide : (1:ℤ) ≤ 1)]
    exact sub_nonpos.mp (no_peak f hf one lo hi (sub_nonpos.mpr (top_bound hp n)))

theorem chord_weak (hp : 4 ≤ p) (n : ℕ) {t : ℤ} (lo : 0 ≤ t) (hi : t ≤ size n) :
    (p+2:ℤ)*cost p n t ≤ cnt p n * t := by
  by_cases h : t = 0
  · subst t; simp [cz p n (by decide : (0:ℤ) ≤ 1)]
  linarith only [chord hp n (t:=t) (by omega) hi, cnt_pos hp n]

end SGraph

/-! ## PGSum -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace SGraph
open Finset hiding cons
open W

variable {p n : ℕ} {i j k : Fin p}

/-- Sum over all length-n words. -/
def total : {n : ℕ} → (W p n → ℤ) → ℤ
 | 0, f => f nil
 | m+1, f => ∑ i : Fin p, total (fun u : W p m => f (cons i u))

theorem total_sub (f g : W p n → ℤ) :
    total (fun u => f u - g u) = total f - total g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [total,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => ih (fun u => f (cons i u)) (fun u => g (cons i u))

theorem total_add (f g : W p n → ℤ) :
    total (fun u => f u + g u) = total f + total g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [total,← sum_add_distrib]
    exact sum_congr rfl fun i _ => ih (fun u => f (cons i u)) (fun u => g (cons i u))

theorem total_sum (s : Finset (Fin p)) (f : Fin p → W p n → ℤ) :
    total (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, total (f i) := by
  induction n with
  | zero => simp only [total]
  | succ m ih =>
    simp only [total]
    rw [sum_comm (s:=s)]
    exact sum_congr rfl fun i _ => ih (fun r u => f r (cons i u))

theorem total_const (p n : ℕ) (x : ℤ) : total (fun _ : W p n => x) = cnt p n*x := by
  induction n with
  | zero => simp [total,cnt]
  | succ n ih =>
    rw [total,cnt_step]
    simp [ih,nsmul_eq_mul,mul_assoc]

def rest (i : Fin p) := (Finset.univ : Finset (Fin p)).erase i
@[simp] lemma rest_mem : j ∈ rest i ↔ j ≠ i := by simp [rest]
theorem rest_card (i : Fin p) : ((rest i).card:ℤ) = (p:ℤ)-1 := by
  have hp := i.isLt
  rw [rest,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem erase_card {s : Finset (Fin p)} (m : i ∈ s) :
    ((s.erase i).card:ℤ) = (s.card:ℤ)-1 := by
  have hp := card_pos.mpr ⟨i,m⟩
  rw [card_erase_of_mem m]; omega

theorem sum_rest (f : Fin p → ℤ) (i : Fin p) :
    ∑ r, f r = f i + ∑ r ∈ rest i, f r :=
  (add_sum_erase _ f (mem_univ i)).symm

theorem two_exceptions {f : Fin p → ℤ} {r : ℤ} (e : i ≠ j)
    (h : ∀ a, a ≠ i → a ≠ j → f a = r) :
    ∑ a, f a = f i + f j + (p-2:ℤ)*r := by
  have jm := rest_mem.mpr (Ne.symm e)
  have off : (∑ a ∈ (rest i).erase j, f a) = ∑ _a ∈ (rest i).erase j, r := by
    refine sum_congr rfl (fun a m => ?_)
    rw [mem_erase,rest_mem] at m
    exact h a m.2 m.1
  rw [sum_rest f i,← add_sum_erase (rest i) f jm,off,sum_const,nsmul_eq_mul,erase_card jm,
      rest_card]
  ring

def coordinateSum (p : ℕ) : ℕ → ℤ
 | 0 => 0
 | n+1 => p*coordinateSum p n + cnt p n * (size n+1)

theorem total_h (i : Fin p) (n : ℕ) : total (fun u : W p n => h i u) = coordinateSum p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, sum_rest _ i, coordinateSum]
    have piece (j : Fin p) (e : j ≠ i) :
        total (fun u : W p n => h i (cons j u)) = coordinateSum p n := by
      simp only [h_ne e]; exact ih
    rw [sum_congr (s₁:=rest i) (s₂:=rest i) (g:=fun _ => coordinateSum p n) rfl
      (fun j hj => piece j (rest_mem.mp hj)),sum_const,nsmul_eq_mul,rest_card]
    simp only [h_self]
    rw [total_add (fun _ => size n+1) (h i),total_const,ih]
    ring

theorem total_cost (n : ℕ) (e : i ≠ j) (t : ℤ) :
    total (fun v : W p n => max 0 (h i v - h j v + t - (size n+1))) = cost p n t := by
  induction n generalizing t with
  | zero => simp [h,size,total,cost]
  | succ n ih =>
    let f (l : Fin p) := total (fun v : W p n =>
      max 0 (h i (cons l v) - h j (cons l v) + t - (size (n+1)+1)))
    have hi : f i = cost p n t := by
      unfold f
      have re (u : W p n) : h i (cons i u) - h j (cons i u) + t - (size (n+1)+1) =
          h i u - h j u + t - (size n+1) := by rw [h_self,h_ne e,size]; omega
      simp only [re,ih]
    have hj : f j = cost p n (t-2*(size n+1)) := by
      unfold f
      have re (u : W p n) : h i (cons j u) - h j (cons j u) + t - (size (n+1)+1) =
          h i u - h j u + (t-2*(size n+1)) - (size n+1) := by
        rw [h_self,h_ne (Ne.symm e),size]; omega
      simp only [re,ih]
    have other (l : Fin p) (li : l ≠ i) (lj : l ≠ j) :
        f l = cost p n (t-(size n+1)) := by
      unfold f
      have re (u : W p n) : h i (cons l u) - h j (cons l u) + t - (size (n+1)+1) =
          h i u - h j u + (t-(size n+1)) - (size n+1) := by
        rw [h_ne li,h_ne lj,size]; omega
      simp only [re,ih]
    rw [total]
    change (∑ l, f l) = _
    rw [two_exceptions e other,hi,hj,cost]
    ring

theorem total_save (i j : Fin p) (u : W p n) (k : Fin p) (e : k ≠ i) :
    total (fun v => save i j u v k) = cost p n (h k u - h j u) := by
  have re (v : W p n) : save i j u v k =
      max 0 (h k v - h i v + (h k u-h j u) - (size n+1)) := by
    unfold save; omega
  simp only [re]
  exact total_cost n e _

end SGraph

/-! ## PGGap -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SGraph
open Finset hiding cons
open W
variable {p n : ℕ} {i j k : Fin p}

def pairs (s : Finset (Fin p)) (u : W p n) : ℤ :=
  ∑ j ∈ s, ∑ k ∈ s, cost p n (h k u - h j u)

theorem across (ne : i ≠ j) (u : W p n) :
    total (fun v => d (cons i u) (cons j v)) =
      cnt p n * (2*size n+1-h j u) - coordinateSum p n -
        ∑ k ∈ rest i, cost p n (h k u-h j u) := by
  have vi (v : W p n) : save i j u v i = 0 := by
    have h1 := hb i u; have h2 := hb j u
    unfold save; omega
  have de (v : W p n) :
      d (cons i u) (cons j v) =
      (2*size n+1-h j u-h i v) - ∑ k ∈ rest i, save i j u v k := by
    rw [d_diff ne,sum_rest _ i,vi,zero_add,direct]
  simp only [de]
  rw [total_sub (fun v => 2*size n+1-h j u-h i v)
     (fun v => ∑ k ∈ rest i, save i j u v k),
     total_sum _ (fun k v => save i j u v k),total_sub (fun _ => 2*size n+1-h j u) (h i),
     total_const,total_h]
  congr 1
  exact sum_congr rfl fun k hk => total_save i j u k (rest_mem.mp hk)

def distSum (x : W p n) : ℤ := total (fun y => d x y)

def endSum (p : ℕ) : ℕ → ℤ
 | 0 => 0
 | n+1 => endSum p n + (p-1:ℤ) * (cnt p n*(2*size n+1)-coordinateSum p n)

def gap (x : W p n) := distSum x - endSum p n + cost p n (size n)

lemma rest_sum (i : Fin p) (u : W p n) : ∑ j ∈ rest i, h j u = size n - h i u := by
  have ht := hsum u
  rw [sum_rest _ i] at ht
  omega

lemma gap_step (i : Fin p) (u : W p n) :
    gap (cons i u) =
      gap u + cnt p n * h i u + (p-3:ℤ) * cost p n (size n) - pairs (rest i) u := by
  have pieces (j : Fin p) (e : j ∈ rest i) :
      total (fun v => d (cons i u) (cons j v)) =
      (cnt p n*(2*size n+1)-coordinateSum p n) - cnt p n * h j u -
        ∑ k ∈ rest i, cost p n (h k u-h j u) := by
    rw [across (Ne.symm (rest_mem.mp e))]
    ring
  have all : distSum (cons i u) = distSum u +
        (p-1:ℤ) * (cnt p n*(2*size n+1)-coordinateSum p n) -
        cnt p n * (size n-h i u) - pairs (rest i) u := by
    unfold distSum
    rw [total,sum_rest _ i,sum_congr rfl pieces, sum_sub_distrib,sum_sub_distrib,
        sum_const,nsmul_eq_mul,rest_card,← Finset.mul_sum,rest_sum,pairs]
    simp only [d_same]; ring
  rw [gap,gap,all,endSum,cost_top]
  ring

/-- A convex sum is maximized when all free mass is put in one coordinate.
The finite inequalities are proved directly without using real interpolation. -/
theorem sum_q_bound (hp : 4 ≤ p) (u : W p n) (s : Finset (Fin p)) :
    ∑ i ∈ s, cost p n (h i u) ≤ cost p n (∑ i ∈ s, h i u) := by
  induction s using Finset.induction_on with
  | empty => simp [cz p n (by decide : (0:ℤ) ≤ 1)]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (add_le_add le_rfl ih).trans
      (subcost hp n (hb i u).1 (sum_nonneg fun j _ => (hb j u).1))

theorem loss (hp : 4 ≤ p) (u : W p n) (s : Finset (Fin p)) (A : ℤ) :
    ∑ i ∈ s, cost p n (A-h i u) ≤
      ((s.card:ℤ)-1) * cost p n A + cost p n (A-∑ i ∈ s, h i u) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_not_mem hi,Nat.cast_succ,sum_insert hi]
    have hn := (hb i u).1
    have hs : 0 ≤ ∑ j ∈ s, h j u := sum_nonneg fun j _ => (hb j u).1
    have cv := convex hp n (a:=A-(h i u+∑ j ∈ s,h j u)) (b:=A) (x:=A-h i u)
      (y:=A-∑ j ∈ s,h j u) (by ring) (by omega) (by omega)
    linarith only [ih,cv]

lemma pair_coarse (hp : 4 ≤ p) (u : W p n) (s : Finset (Fin p)) (hne : s.Nonempty) :
    pairs s u ≤ ((s.card:ℤ)-1) * cost p n (∑ k ∈ s, h k u) := by
  have hpos := Finset.card_pos.mpr hne
  have one (k : Fin p) (hk : k ∈ s) :
      ∑ j ∈ s, cost p n (h k u-h j u) ≤ ((s.card:ℤ)-1)*cost p n (h k u) := by
    rw [← add_sum_erase s _ hk,sub_self,cz p n (by decide : (0:ℤ) ≤ 1),zero_add]
    have z : (∑ _j ∈ s.erase k, cost p n (h k u)) =
         ((s.card:ℤ)-1)*cost p n (h k u) := by rw [sum_const,nsmul_eq_mul,erase_card hk]
    rw [← z]
    exact sum_le_sum fun j _ => cm hp n (sub_le_self _ (hb j u).1)
  rw [pairs,sum_comm]
  have z := sum_le_sum one
  rw [←Finset.mul_sum] at z
  exact z.trans (mul_le_mul_of_nonneg_left (sum_q_bound hp u s) (by omega))

lemma pair_fine (hp : 4 ≤ p) (u : W p n) (s : Finset (Fin p))
    (hs : 2 ≤ s.card) (hj : j ∈ s) (hm : ∀ i ∈ s, h i u ≤ h j u) :
    let A := h j u
    let c := ∑ i ∈ s.erase j, h i u
    pairs s u ≤ cost p n (A-c) + ((s.card:ℤ)-2)*(cost p n A+cost p n c) := by
  let t := s.erase j
  have ht : (t.card:ℤ) = s.card-1 := erase_card hj
  have hn : t.Nonempty := Finset.card_pos.mp (by omega)
  have zero (k : Fin p) (hk : k ∈ s) : cost p n (h k u-h j u) = 0 :=
    cz p n (by have := hm k hk; omega)
  have e : pairs s u = (∑ i ∈ t, cost p n (h j u-h i u)) + pairs t u := by
    rw [pairs,← add_sum_erase s _ hj, sum_eq_zero zero, zero_add,pairs]
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun i _ => (add_sum_erase s (fun k => cost p n (h k u-h i u)) hj).symm)
  have h1 := loss hp u t (h j u)
  have h2 := pair_coarse hp u t hn
  rw [ht] at h1 h2
  rw [e]
  change _ ≤ cost p n (h j u-∑ i ∈ t,h i u)+((s.card:ℤ)-2)*
    (cost p n (h j u)+cost p n (∑ i ∈ t,h i u))
  linarith only [h1,h2]

end SGraph

/-! ## PGCompare -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SGraph
open Finset hiding cons
open W
variable {p n : ℕ} {i j : Fin p}

def peak : {n : ℕ} → W p n → ℤ
  | 0,nil => 0
  | m+1,cons i u => size m+1+h i u

lemma attain (i : Fin p) (u : W p n) : ∃ j, h j u = peak u := by
  cases u with
  | nil => exact ⟨i,rfl⟩
  | cons j u => exact ⟨j,h_self j u⟩

lemma max_bound (u : W p n) (i : Fin p) : h i u ≤ peak u := by
  cases u with
  | nil => exact le_rfl
  | @cons n j u =>
    by_cases e : j=i
    · subst j; rw [h_self,peak]
    rw [h_ne e,peak]
    have := hb i u; have := hb j u; omega

lemma peak_bound (u : W p n) : peak u ≤ size n ∧
    (size n=0 ∨ size n+1 ≤ 2*peak u) ∧ 0 ≤ peak u := by
  cases u with
  | nil => simp [size,peak]
  | @cons n i u =>
    have := hb i u; have := size_nonneg n; rw [size,peak]; omega

def slack (u : W p n) : ℤ := gap u - cost p n (2*peak u-size n)

theorem step (i : Fin p) (u : W p n) :
    slack (cons i u) = slack u + cnt p n * h i u + cost p n (2*peak u-size n)
      + (p-3:ℤ)*cost p n (size n) - pairs (rest i) u - cost p (n+1) (1+2*h i u) := by
  unfold slack
  rw [gap_step,peak,size,show 2*(size n+1+h i u)-(2*size n+1)=1+2*h i u by omega]
  ring

private lemma small_penalty (hp : 4 ≤ p) {a : ℤ} (ha : 0 ≤ a)
    (hu : 1+2*a ≤ size n) :
    2*cost p n (1+2*a) ≤ cnt p n*a ∧
    (cnt p n*a ≤ 2*cost p n (1+2*a) → a=0) := by
  have h1 := chord hp n (by omega : 1 ≤ 1+2*a) hu
  have h2 := mul_le_mul_of_nonneg_right (show (5:ℤ) ≤ p+2 by omega) (cn hp n (1+2*a))
  have h3 := cnt_pos hp n
  have h4 := mul_nonneg h3.le ha
  constructor
  · linarith only [h1,h2,h4]
  · intro he
    by_contra ne
    have hv := mul_pos h3 (show 0 < a by omega)
    linarith only [h1,h2,he,hv]

private lemma large_penalty (hp : 4 ≤ p) {r : ℤ} (hr : 0 ≤ r)
    (hu : 1+2*r ≤ size n) :
    (p-2:ℤ)*cost p n r + cost p n (1+2*r) ≤ cnt p n*r ∧
    (cnt p n*r ≤ (p-2:ℤ)*cost p n r + cost p n (1+2*r) → r=0) := by
  have h1 := chord hp n (by omega : 1 ≤ 1+2*r) hu
  have h2 := mul_le_mul_of_nonneg_left (chord_weak hp n hr (by omega)) (by omega : 0 ≤ (p:ℤ)-2)
  have h3 := cnt_pos hp n
  have h4 := mul_nonneg h3.le hr
  have h5 : 0 < (p:ℤ)+2 := by omega
  constructor
  · apply le_of_mul_le_mul_left _ h5
    linarith only [h1,h2,h4]
  · intro he
    have he' := mul_le_mul_of_nonneg_left he h5.le
    have ez : cnt p n * r = 0 := by linarith only [h1,h2,h4,he']
    exact (mul_eq_zero.mp ez).resolve_left h3.ne'

theorem lead (hp : 4 ≤ p) (i : Fin p) (u : W p n) (e : h i u = peak u)
    (hn : 0 < size n) :
    slack u ≤ slack (cons i u) ∧
    (slack (cons i u) = slack u → peak u = size n) := by
  let r := size n-peak u
  let d := 2*peak u-size n
  have pb := peak_bound u
  have hr : 0 ≤ r := by unfold r; omega
  have hrr : 1+2*r ≤ size n := by unfold r; omega
  have dh : d ≤ size n := by unfold d; omega
  have hsize := rest_card i
  have hne : (rest i).Nonempty := card_pos.mp (by omega)
  have bound := pair_coarse hp u _ hne
  rw [rest_sum,e,hsize,show (p:ℤ)-1-1=p-2 by ring] at bound
  change pairs (rest i) u ≤ (p-2:ℤ)*cost p n r at bound
  have hs := step i u
  rw [e,show 1+2*peak u = size n+1+d by unfold d; omega,high p (by omega),
      show size n+1-d = 1+2*r by unfold r d; omega] at hs
  have cap := mul_le_mul_of_nonneg_left (cm hp n dh) (by omega : 0 ≤ (p:ℤ)-3)
  have pen := large_penalty hp hr hrr
  have same : cnt p n*peak u = cnt p n*d+cnt p n*r := by unfold d r; ring
  change slack (cons i u) = slack u + cnt p n*peak u + cost p n d +
    (p-3:ℤ)*cost p n (size n) - pairs (rest i) u -
    (cnt p n*d+cost p n (1+2*r)+(p-2:ℤ)*cost p n d) at hs
  constructor
  · linarith only [hs,cap,bound,pen.1,same]
  · intro eq
    have z := pen.2 (by linarith only [eq,hs,cap,bound,same])
    unfold r at z; omega

theorem trail (hp : 4 ≤ p) (i : Fin p) (u : W p n) (e : h i u < peak u) :
    slack u ≤ slack (cons i u) ∧
    (slack (cons i u) = slack u → peak u = size n) := by
  obtain ⟨j,hj⟩ := attain i u
  have ne : j ≠ i := by intro ee; subst j; omega
  have jm : j ∈ rest i := rest_mem.mpr ne
  have pb := peak_bound u
  have hsize := rest_card i
  have hb' := hb i u
  let a := h i u
  let A := peak u
  let c := ∑ r ∈ (rest i).erase j, h r u
  have he : A+c = size n-a := by
    unfold A a c
    rw [← hj,add_sum_erase _ (fun r => h r u) jm,rest_sum]
  have cn' : 0 ≤ c := sum_nonneg (fun r _ => (hb r u).1)
  have an : 0 ≤ a := hb'.1
  have ax : a < A := e
  have Apos : 0 < A := by omega
  have Ah : size n+1 ≤ 2*A := by unfold A; omega
  have hlim : 1+2*a ≤ size n := by omega
  have fo := pair_fine hp u (rest i) (by omega) jm (fun l _ => hj.symm ▸ max_bound u l)
  dsimp only at fo
  rw [hj,hsize,show (p:ℤ)-1-2=p-3 by ring] at fo
  change pairs (rest i) u ≤ cost p n (A-c) + (p-3:ℤ)*(cost p n A+cost p n c) at fo
  have sumcap := (subcost hp n Apos.le cn').trans
    (cm hp n (show A+c ≤ size n by omega))
  have cpos : 0 < (p:ℤ)-3 := by omega
  have cap := mul_le_mul_of_nonneg_left sumcap cpos.le
  have lip' := lip hp n (x:=2*A-size n) (y:=A-c) (by omega) (by omega)
  rw [show A-c-(2*A-size n)=a by omega] at lip'
  have pen := small_penalty hp an hlim
  have hs := step i u
  change slack (cons i u) = slack u + cnt p n*a + cost p n (2*A-size n) +
    (p-3:ℤ)*cost p n (size n) - pairs (rest i) u - cost p (n+1) (1+2*a) at hs
  rw [low p (by omega)] at hs
  constructor
  · linarith only [hs,cap,fo,pen.1,lip']
  · intro eq
    have az := pen.2 (by linarith only [eq,hs,cap,fo,lip'])
    have cz' : c ≤ 0 := by
      apply le_of_not_gt
      intro cc
      have hlt := strict_sub hp n Apos cc
      rw [show A+c=size n by omega] at hlt
      have strict := mul_lt_mul_of_pos_left hlt cpos
      linarith only [eq,hs,strict,fo,pen.1,lip']
    change A = _
    omega

end SGraph

/-! ## PGMed -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SGraph
open Finset hiding cons
open W
variable {p n : ℕ} {i j : Fin p}

theorem slack_growth (hp : 4 ≤ p) (i : Fin p) (u : W p n) :
    slack u ≤ slack (cons i u) ∧ (slack (cons i u) = slack u → peak u = size n) := by
  cases n with
  | zero =>
    cases u
    have ss : pairs (rest i) nil = 0 := by simp [pairs,h,cost]
    rw [step,ss]
    simp [peak,h,size,cost]
  | succ n =>
    rcases (max_bound u i).eq_or_lt with e | e
    · exact lead hp i u e (size_pos n)
    · exact trail hp i u e

theorem slack_nonneg (hp : 4 ≤ p) (u : W p n) : 0 ≤ slack u := by
  induction u with
  | nil => simp [slack,peak,size,gap,distSum,endSum,total,d,cost]
  | cons i u ih => exact ih.trans (slack_growth hp i u).1

theorem gap_nonneg (hp : 4 ≤ p) (u : W p n) : 0 ≤ gap u := by
  exact (cn hp n _).trans (sub_nonneg.mp (slack_nonneg hp u))

theorem gap_corner (i : Fin p) (n : ℕ) : gap (corner i n) = cost p n (size n) := by
  induction n with
  | zero => simp [gap,distSum,total,d,endSum,corner,size,cost]
  | succ n ih =>
    have no : pairs (rest i) (corner i n) = 0 := by
      apply sum_eq_zero
      intro j hj
      apply sum_eq_zero
      intro k hk
      rw [hc_ne (Ne.symm (rest_mem.mp hk)),hc_ne (Ne.symm (rest_mem.mp hj)),
          cz p n (by decide : (0:ℤ)-0 ≤ 1)]
    rw [corner,gap_step,no,hc,ih,cost_top]; ring

lemma one_letter_pair (e : i ≠ j) (n : ℕ) :
    pairs (rest i) (corner j n) = (p-2:ℤ)*cost p n (size n) := by
  have mj := rest_mem.mpr (Ne.symm e)
  have f (r : Fin p) :
      (∑ k ∈ rest i, cost p n (h k (corner j n)-h r (corner j n))) =
      if r=j then 0 else cost p n (size n) := by
    rw [sum_eq_single j]
    · rw [hc]
      by_cases h : r=j
      · subst r; rw [hc,sub_self,cz p n (by decide : (0:ℤ) ≤ 1),if_pos rfl]
      rw [hc_ne (Ne.symm h),sub_zero,if_neg h]
    · intro k _ ne
      have := hb r (corner j n)
      rw [hc_ne (Ne.symm ne)]
      exact cz p n (by omega)
    · simp [mj]
  unfold pairs
  simp only [f]
  rw [←add_sum_erase _ _ mj,if_pos rfl,zero_add]
  have eq : (∑ r ∈ (rest i).erase j, if r=j then 0 else cost p n (size n)) =
         ∑ _r ∈ (rest i).erase j, cost p n (size n) :=
    sum_congr rfl fun r hr => if_neg (mem_erase.mp hr).1
  rw [eq,sum_const,nsmul_eq_mul,erase_card mj,rest_card]; ring

theorem almost (e : i ≠ j) (n : ℕ) : gap (cons i (corner j n)) = 0 := by
  rw [gap_step,one_letter_pair e,hc_ne (Ne.symm e),gap_corner]; ring

theorem zero_class (hp : 4 ≤ p) (i : Fin p) (u : W p (n+1)) :
    gap (cons i u) = 0 ↔ ∃ j : Fin p, i ≠ j ∧ u = corner j (n+1) := by
  constructor
  · intro hz
    have hg := slack_growth hp i u
    have sn := slack_nonneg hp u
    have sl := slack_nonneg hp (cons i u)
    have upper : slack (cons i u) ≤ 0 := by
      rw [slack,hz]
      exact sub_nonpos.mpr (cn hp _ _)
    have ht := hg.2 (by omega)
    obtain ⟨j,hj⟩ := attain i u
    have eq := (h_full j u).mp (hj.trans ht)
    refine ⟨j,?_,eq⟩
    intro bad
    subst u; subst j
    change gap (corner i (n+1+1)) = 0 at hz
    rw [gap_corner] at hz
    have he : 1 < size (n+1+1) := by rw [size]; have := size_pos n; omega
    exact (cp hp (n+1+1) he).ne' hz
  · rintro ⟨j,e,rfl⟩
    exact almost e _

def Median (u : W p n) := ∀ x : W p n, distSum u ≤ distSum x

theorem med_zero (hp : 4 ≤ p) (u : W p (n+2)) : Median u ↔ gap u = 0 := by
  constructor
  · intro h
    let i : Fin p := ⟨0,by omega⟩
    let j : Fin p := ⟨1,by omega⟩
    have e : i ≠ j := by intro hh; have he := congrArg Fin.val hh; simp [i,j] at he
    have eq : gap (p:=p) (n:=n+2) (cons i (corner j (n+1))) = 0 := almost e (n+1)
    have a := h (cons i (corner j (n+1)))
    have b := gap_nonneg hp u
    unfold gap at *
    linarith only [a,b,eq]
  · intro h x
    have ex := gap_nonneg hp x
    unfold gap at ex h
    linarith only [ex,h]

theorem classification (hp : 4 ≤ p) (i : Fin p) (u : W p (n+1)) :
    Median (cons i u) ↔ ∃ j : Fin p, i ≠ j ∧ u = corner j (n+1) := by
  rw [med_zero hp,zero_class hp]

abbrev Picks (p : ℕ) := Σ i : Fin p, ↥(rest i)

theorem num_picks (p : ℕ) : Fintype.card (Picks p) = p*(p-1) := by
  have each (i : Fin p) : Fintype.card ↥(rest i) = p-1 := by
    rw [Fintype.card_coe,rest,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [Fintype.card_sigma]
  simp [each]

def point (n : ℕ) (u : Picks p) : W p (n+2) := cons u.1 (corner u.2.1 (n+1))

theorem distinct (n : ℕ) : Function.Injective (point (p:=p) n) := by
  rintro ⟨i,⟨j,hj⟩⟩ ⟨x,⟨y,hy⟩⟩ he
  simp only [point,corner,W.cons.injEq] at he
  rcases he with ⟨rfl,rfl,_⟩; rfl

theorem med_list (hp : 4 ≤ p) (u : W p (n+2)) :
    Median u ↔ ∃ t : Picks p, point n t = u := by
  constructor
  · intro h
    cases u with
    | cons i u =>
      obtain ⟨j,e,rfl⟩ := (classification hp i u).mp h
      exact ⟨⟨i,⟨j,rest_mem.mpr (Ne.symm e)⟩⟩,rfl⟩
  · rintro ⟨⟨i,⟨j,hj⟩⟩,rfl⟩
    exact (classification hp i _).mpr ⟨j,Ne.symm (rest_mem.mp hj),rfl⟩

/-- Precisely p(p-1) medians, all ij^(n+1) for i≠j. -/
theorem all_bases (p n : ℕ) (hp : 4 ≤ p) :
    Fintype.card (Picks p) = p*(p-1) ∧ Function.Injective (point (p:=p) n) ∧
    ∀ u : W p (n+2), Median u ↔ ∃ t : Picks p, point n t = u :=
  ⟨num_picks p,distinct n,med_list hp⟩

end SGraph

/-! ## PGValue -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace SGraph
open W Finset
variable {p n : ℕ}

theorem coords_eq (p n : ℕ) : p * coordinateSum p n = cnt p n * size n := by
  induction n with
  | zero => simp [coordinateSum,size]
  | succ n ih =>
    rw [coordinateSum,cnt_step,size]
    linear_combination (p:ℤ) * ih

theorem end_eq (p n : ℕ) : p*endSum p n = ((p:ℤ)-1)*cnt p n*size n := by
  induction n with
  | zero => simp [endSum,size]
  | succ n ih =>
    rw [endSum,cnt_step,size]
    linear_combination ih - ((p:ℤ)-1)*coords_eq p n

theorem size_eq (p n : ℕ) :
    cnt p n * size n = (2*(p:ℤ))^n - (p:ℤ)^n := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    rw [cnt_step,size,pow_succ,pow_succ (p:ℤ)]
    unfold cnt at *
    linear_combination 2*(p:ℤ)*ih

theorem cost_eval (p n : ℕ) :
    2*((p:ℤ)+2)*cost p n (size n) =
      2*(2*(p:ℤ))^n - (p+2:ℤ)*(p:ℤ)^n + (p:ℤ)*(p-2:ℤ)^n := by
  induction n with
  | zero => simp [size,cost]
  | succ n ih =>
    rw [cost_top,size_eq,pow_succ,pow_succ (p:ℤ),pow_succ ((p:ℤ)-2)]
    linear_combination ((p:ℤ)-2)*ih

def rhs (p n : ℕ) := 2*((p:ℤ)^2-2)*(2*(p:ℤ))^n -
    ((p:ℤ)^2-4)*(p:ℤ)^n - (p:ℤ)^2*((p:ℤ)-2)^n

theorem value (u : W p n) :
    (2*p*(p+2):ℤ) * distSum u =
    rhs p n + (2*p*(p+2):ℤ)*gap u := by
  unfold gap rhs
  linear_combination (2*((p:ℤ)+2))*end_eq p n +
    (2*((p:ℤ)+2)*((p:ℤ)-1))*size_eq p n - (p:ℤ)*cost_eval p n

theorem minimum (hp : 4 ≤ p) (u : W p (n+2)) :
    rhs p (n+2) ≤ (2*p*(p+2):ℤ)*distSum u ∧
    ((2*p*(p+2):ℤ)*distSum u = rhs p (n+2) ↔ Median u) := by
  have pz : 0 < (p:ℤ) := by omega
  have pos : 0 < (2*p*(p+2):ℤ) := by positivity
  rw [value,med_zero hp]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg pos.le (gap_nonneg hp u))
  · rw [add_eq_left,mul_eq_zero,or_iff_right pos.ne']

theorem order_one (i : Fin p) : Median (cons i nil) := by
  intro x
  cases x with
  | cons j u =>
    cases u
    have h (r : Fin p) : gap (cons r nil) = 0 := by
      change gap (corner r 1) = 0
      rw [gap_corner,cz _ _ (by decide : size 1 ≤ 1)]
    have hi := h i
    have hj := h j
    unfold gap at hi hj
    omega

theorem graph_statement (p n : ℕ) (hp : 4 ≤ p) :
    (∃ dist : W p (n+2) → W p (n+2) → ℤ, ∀ x y, Shortest x y (dist x y)) ∧
    Fintype.card (Picks p) = p*(p-1) ∧ Function.Injective (point (p:=p) n) ∧
    ∀ dist : W p (n+2) → W p (n+2) → ℤ, (∀ x y, Shortest x y (dist x y)) →
      ∀ u, (∀ x, total (dist u) ≤ total (dist x)) ↔ ∃ t : Picks p, point n t = u := by
  refine ⟨⟨d,d_shortest⟩,num_picks p,distinct n,?_⟩
  intro dist hdist u
  have he : dist = d := by funext x y; exact distance_unique (hdist x y)
  rw [he]; exact med_list hp u

end SGraph

#print axioms SGraph.d_shortest
#print axioms SGraph.all_bases
#print axioms SGraph.minimum
#print axioms SGraph.order_one
#print axioms SGraph.graph_statement
