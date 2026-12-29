import Binet
import Mathlib.Algebra.BigOperators.Fin

/-!
# First terms of Hankel minors for alternating graded walks

Two rectangular steps can have different sizes, coefficients and gradings.
The conclusion is a ring identity with a factored remainder. No division,
positivity, nonsingularity or limiting argument is needed.
-/
set_option autoImplicit false

noncomputable section

namespace GradedWalk
open Finset Matrix
open scoped Classical

variable {R : Type*} [CommRing R] {k m n : ℕ}

/-- `y` has the indicated term at degree `d`, with an error divisible by `x^(d+2)`.
The displayed coefficient can vanish. -/
def Starts (x : R) (d : ℕ) (y a : R) : Prop :=
  ∃ z : R, y = x ^ d * (a + x ^ 2 * z)

theorem Starts.divides {x y a : R} {d : ℕ} (h : Starts x d y a) :
    x ^ d ∣ y := by
  obtain ⟨z, hz⟩ := h
  exact ⟨_, hz⟩

theorem Starts.mul {x y z a b : R} {d e : ℕ} (h : Starts x d y a)
    (g : Starts x e z b) : Starts x (d + e) (y * z) (a * b) := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := g
  refine ⟨a*q + b*p + x^2*p*q, ?_⟩
  rw [pow_add]
  ring

private theorem single_term {ι : Type*} [Fintype ι] {x z : R} {d : ℕ}
    (f : ι → R) (a : ι) (main : Starts x d (f a) z)
    (tail : ∀ i, i ≠ a → x ^ (d + 2) ∣ f i) :
    Starts x d (∑ i, f i) z := by
  have hd : x ^ (d + 2) ∣ ∑ i ∈ univ.erase a, f i :=
    Finset.dvd_sum fun i hi => tail i (mem_erase.mp hi).1
  obtain ⟨b, hb⟩ := main
  obtain ⟨c, hc⟩ := hd
  refine ⟨b+c, ?_⟩
  rw [← add_sum_erase univ f (mem_univ a), hb, hc, pow_add]
  ring

/-- First `k` indices. -/
def initial (h : k ≤ n) : Pick k n :=
  ⟨fun i => ⟨i.val, i.isLt.trans_le h⟩, fun _ _ h => h⟩

/-- Indices `1,...,k`. -/
def offset (h : k + 1 ≤ n) : Pick k n :=
  ⟨fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt |>.trans_le h⟩,
    fun _ _ h => Nat.succ_lt_succ h⟩

/-- Weight of a choice of rows. -/
def mass (w : ℕ → ℕ) (p : Pick k n) : ℕ :=
  ∑ i, w (p.val i).val

def base (w : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i : Fin k, w i.val

@[simp] theorem mass_initial (w : ℕ → ℕ) (h : k ≤ n) :
    mass w (initial h) = base w k := rfl

private theorem pick_le (p : Pick k n) (i : Fin k) : i.val ≤ (p.val i).val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h : (p.val i.castSucc).val < (p.val i.succ).val :=
        p.property (Fin.castSucc_lt_succ i)
      exact Nat.succ_le_of_lt (ih.trans_lt h)

private theorem mass_strict {w : ℕ → ℕ} (hw : StrictMono w)
    (h : k ≤ n) (p : Pick k n) (hne : p ≠ initial h) :
    base w k < mass w p := by
  have he : ∃ i, i.val < (p.val i).val := by
    by_contra hbad
    apply hne
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact ((pick_le p i).eq_or_lt.resolve_right fun t => hbad ⟨i, t⟩).symm
  obtain ⟨i, hi⟩ := he
  exact Finset.sum_lt_sum (fun j _ => hw.monotone (pick_le p j)) ⟨i, mem_univ _, hw hi⟩

/-- Entry `(i,j)` acquires degree `a i + b j + c`. -/
def layer (x : R) (a b : ℕ → ℕ) (c : ℕ) (C : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin m) (Fin n) R :=
  of fun i j => x ^ (a i.val + b j.val + c) * C i j

theorem layer_minor (x : R) (a b : ℕ → ℕ) (c : ℕ)
    (C : Matrix (Fin m) (Fin n) R) (p : Pick k m) (q : Pick k n) :
    ((layer x a b c C).submatrix p.val q.val).det =
      x ^ (mass a p + mass b q + k*c) * (C.submatrix p.val q.val).det := by
  let v := fun i : Fin k => x ^ a (p.val i).val
  let w := fun j : Fin k => x ^ (b (q.val j).val + c)
  let D := C.submatrix p.val q.val
  have he : (layer x a b c C).submatrix p.val q.val =
      of fun i j => v i * (of fun i j => w j * D i j) i j := by
    ext i j
    simp only [layer, submatrix_apply, of_apply, v, w, D, pow_add]
    ring
  rw [he, det_mul_column, det_mul_row]
  simp only [v, w, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [mass, pow_add, D]
  ring

/-- A common degree bound for every maximal minor and a distinguished term
for the first `k` rows. -/
structure Front (x : R) (w : ℕ → ℕ) (h : k ≤ n) (q : ℕ)
    (Y : Matrix (Fin n) (Fin k) R) (v : R) : Prop where
  all : ∀ p : Pick k n, x ^ (mass w p + q) ∣ (Y.submatrix p.val id).det
  top : Starts x (base w k + q) (Y.submatrix (initial h).val id).det v

variable {x v z : R} {a b : ℕ → ℕ} {u q : ℕ}
  {hn : k ≤ n} {hm : k ≤ m} {Y : Matrix (Fin n) (Fin k) R}

/-- Passing across one layer pays the masses of the first `k` inner
indices twice. This also gives the coefficient for any selected outer rows. -/
theorem Front.through (hy : Front x b hn q Y v)
    (hb : StrictMono b) (a : ℕ → ℕ) (c : ℕ) (C : Matrix (Fin m) (Fin n) R)
    (p : Pick k m) :
    Starts x (mass a p + (q + k*c + 2*base b k))
      ((layer x a b c C * Y).submatrix p.val id).det
      ((C.submatrix p.val (initial hn).val).det * v) := by
  let L := layer x a b c C
  change Starts _ _ (L.submatrix p.val id * Y).det _
  rw [binet]
  apply single_term _ (initial hn)
  · change Starts _ _ ((L.submatrix p.val (initial hn).val).det *
        (Y.submatrix (initial hn).val id).det) _
    have hL : Starts x (mass a p + base b k + k*c)
        (L.submatrix p.val (initial hn).val).det
        (C.submatrix p.val (initial hn).val).det := by
      refine ⟨0, ?_⟩
      rw [show L = _ from rfl, layer_minor x a b c C p (initial hn)]
      simp
    rw [show mass a p + (q + k*c + 2*base b k) =
        mass a p + base b k + k*c + (base b k + q) by omega]
    exact hL.mul hy.top
  · intro s hs
    change _ ∣ (L.submatrix p.val s.val).det * (Y.submatrix s.val id).det
    have he := mass_strict hb hn s hs
    have e : x ^ (mass a p + mass b s + k*c) ∣ (L.submatrix p.val s.val).det :=
      ⟨_, layer_minor x a b c C p s⟩
    have d := mul_dvd_mul e (hy.all s)
    rw [← pow_add] at d
    exact (pow_dvd_pow x (by omega)).trans d

/-- Leading principal minor of a possibly rectangular matrix. -/
def corner (C : Matrix (Fin m) (Fin n) R) (hm : k ≤ m) (hn : k ≤ n) : R :=
  (C.submatrix (initial hm).val (initial hn).val).det

theorem Front.advance (hy : Front x b hn q Y v)
    (hb : StrictMono b) (a : ℕ → ℕ) (c : ℕ)
    (C : Matrix (Fin m) (Fin n) R) (hm : k ≤ m) :
    Front x a hm (q + k*c + 2*base b k) (layer x a b c C * Y)
      (corner C hm hn * v) where
  all p := (hy.through hb a c C p).divides
  top := hy.through hb a c C (initial hm)

/-- Endpoint pairing of two families of minors with a common grading. -/
theorem Front.pair {X : Matrix (Fin n) (Fin k) R}
    (hx : Front x a hn u X z) (hy : Front x a hn q Y v) (ha : StrictMono a) :
    Starts x (u + q + 2*base a k) (Xᵀ * Y).det (z*v) := by
  rw [binet]
  apply single_term _ (initial hn)
  · rw [← transpose_submatrix, det_transpose,
      show u + q + 2*base a k = base a k + u + (base a k + q) by omega]
    exact hx.top.mul hy.top
  · intro p hp
    rw [← transpose_submatrix, det_transpose]
    have he := mass_strict ha hn p hp
    have d := mul_dvd_mul (hx.all p) (hy.all p)
    rw [← pow_add] at d
    exact (pow_dvd_pow x (by omega)).trans d


/-- Alternating weighted steps. The two populations can have different sizes. -/
structure Steps (R : Type*) (m n : ℕ) where
  a : ℕ → ℕ
  b : ℕ → ℕ
  ha : StrictMono a
  hb : StrictMono b
  root : a 0 = 0
  c : ℕ
  d : ℕ
  C : Matrix (Fin m) (Fin n) R
  D : Matrix (Fin n) (Fin m) R

namespace Steps

variable (T : Steps R m n)

/-- One complete return to the first population. -/
def transfer (x : R) :=
  layer x T.a T.b T.c T.C * layer x T.b T.a T.d T.D

/-- Degree of one full step on `k` simultaneous indices. -/
def cost (k : ℕ) : ℕ :=
  k*T.d + 2*base T.a k + k*T.c + 2*base T.b k

/-- First coefficient for a full step on the lowest `k` indices. -/
def stay (hm : k ≤ m) (hn : k ≤ n) : R := corner T.C hm hn * corner T.D hn hm

/-- First coefficient for the full step next to an inserted time-zero column. -/
def lift (hm : k + 1 ≤ m) (hn : k ≤ n) : R :=
  (T.C.submatrix (offset hm).val (initial hn).val).det *
    corner T.D hn (Nat.le_of_succ_le hm)

/-- Reverse the directions of both steps for the second list of times. -/
def rev : Steps R m n :=
  ⟨T.a, T.b, T.ha, T.hb, T.root, T.d, T.c, T.Dᵀ, T.Cᵀ⟩

theorem rev_transfer (x : R) : T.rev.transfer x = (T.transfer x)ᵀ := by
  simp only [transfer, rev, transpose_mul]
  congr 1
  · ext i j
    simp only [layer, of_apply, transpose_apply]
    rw [add_comm (T.a _) (T.b _)]
  · ext i j
    simp only [layer, of_apply, transpose_apply]
    rw [add_comm (T.b _) (T.a _)]

variable {Z : Matrix (Fin m) (Fin k) R}

theorem step_rows (hz : Front x T.a hm q Z v) (hn : k ≤ n) (p : Pick k m) :
    Starts x (mass T.a p + (q + T.cost k))
      ((T.transfer x * Z).submatrix p.val id).det
      ((T.C.submatrix p.val (initial hn).val).det * corner T.D hn hm * v) := by
  have f := hz.advance T.ha T.b T.d T.D hn
  have g := f.through T.hb T.a T.c T.C p
  rw [transfer, Matrix.mul_assoc, mul_assoc]
  simpa only [cost, Nat.add_assoc] using g

theorem step_front (hz : Front x T.a hm q Z v) (hn : k ≤ n) :
    Front x T.a hm (q + T.cost k) (T.transfer x * Z) (T.stay hm hn * v) where
  all p := (T.step_rows hz hn p).divides
  top := T.step_rows hz hn (initial hm)

theorem power_front (hz : Front x T.a hm q Z v) (hn : k ≤ n) (j : ℕ) :
    Front x T.a hm (q + j * T.cost k) (T.transfer x ^ j * Z)
      (T.stay hm hn ^ j * v) := by
  induction j with
  | zero => simpa using hz
  | succ j ih =>
    rw [pow_succ', Matrix.mul_assoc, pow_succ', mul_assoc, Nat.succ_mul, ← Nat.add_assoc]
    exact T.step_front ih hn

end Steps

section Times

variable [NeZero m]

/-- Time at column `i`. Each entry of `g` counts unused times before that column. -/
def time (g : Fin k → ℕ) (i : Fin k) : ℕ :=
  i.val + ∑ j : Fin k, if j ≤ i then g j else 0

@[simp] theorem time_zero (g : Fin (k+1) → ℕ) : time g 0 = g 0 := by
  simp [time, Fin.sum_univ_succ]

theorem time_succ (g : Fin (k+1) → ℕ) (i : Fin k) :
    time g i.succ = g 0 + (1 + time (g ∘ Fin.succ) i) := by
  simp only [time, Fin.sum_univ_succ, Fin.zero_le, if_true, Fin.succ_le_succ_iff,
    Fin.val_succ, Function.comp_apply]
  omega

/-- Matrix of walks from the boundary state `0` at the recorded times. -/
def walks (L : Matrix (Fin m) (Fin m) R) (g : Fin k → ℕ) : Matrix (Fin m) (Fin k) R :=
  of fun i j => (L ^ time g j) i 0

/-- Place the initial column before the current walks. -/
def start (Z : Matrix (Fin m) (Fin k) R) : Matrix (Fin m) (Fin (k+1)) R :=
  of fun i j => Fin.cases (if i = 0 then 1 else 0) (fun j => Z i j) j

theorem walks_step (L : Matrix (Fin m) (Fin m) R) (g : Fin (k+1) → ℕ) :
    walks L g = L ^ g 0 * start (L * walks L (g ∘ Fin.succ)) := by
  ext i j
  cases j using Fin.cases with
  | zero =>
    simp [walks, Matrix.mul_apply, start]
  | succ j =>
    simp only [walks, of_apply, time_succ, pow_add, pow_one, Matrix.mul_apply, start,
      Fin.cases_succ]

/-- The minor with the initial column is zero unless it selects row zero.
In that case expansion deletes the first row and column. -/
theorem det_start (Z : Matrix (Fin m) (Fin k) R) (p : Pick (k+1) m) :
    ((start Z).submatrix p.val id).det =
      if p.val 0 = 0 then (Z.submatrix (p.val ∘ Fin.succ) id).det else 0 := by
  rw [det_succ_column_zero, Finset.sum_eq_single 0]
  · simp only [submatrix_apply, id_eq, Fin.val_zero, pow_zero, one_mul,
      Fin.succAbove_zero]
    have h : ((start Z).submatrix p.val id).submatrix Fin.succ Fin.succ =
        Z.submatrix (p.val ∘ Fin.succ) id := by
      ext i j
      simp only [start, submatrix_apply, id_eq, of_apply, Fin.cases_succ,
        Function.comp_apply]
    rw [h]
    simp [start, ite_mul]
  · intro i _ hi
    have lo : (0 : Fin m) ≤ p.val 0 := Nat.zero_le _
    have ne := (lo.trans_lt (p.property (Fin.pos_of_ne_zero hi))).ne'
    simp [start, ne]
  · simp

end Times


namespace Steps

variable (T : Steps R m n) [NeZero m] {Z : Matrix (Fin m) (Fin k) R}

private theorem start_front (hz : Front x T.a hm q Z v)
    (hle : k+1 ≤ m) (hr : k ≤ n) :
    Front x T.a hle (q + T.cost k) (start (T.transfer x * Z))
      (T.lift hle hr * v) where
  all p := by
    rw [det_start]
    split
    next hp =>
      let s : Pick k m := ⟨p.val ∘ Fin.succ, p.property.comp Fin.strictMono_succ⟩
      have he : mass T.a p = mass T.a s := by
        rw [mass, Fin.sum_univ_succ, hp, Fin.val_zero, T.root, zero_add]
        rfl
      rw [he]
      exact (T.step_rows hz hr s).divides
    next => exact dvd_zero _
  top := by
    rw [det_start, if_pos (show (initial hle).val 0 = 0 from rfl)]
    have e : base T.a (k+1) = mass T.a (offset hle) := by
      rw [base, Fin.sum_univ_succ, Fin.val_zero, T.root, zero_add]
      rfl
    rw [e]
    exact T.step_rows hz hr (offset hle)

/-- Exponent accumulated by the walks, apart from the weight of the last rows. -/
def degree : (r : ℕ) → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | r+1, g => degree r (g ∘ Fin.succ) + T.cost r + g 0 * T.cost (r+1)

/-- Product of the corner factors for one list of times. -/
def factor : (r : ℕ) → (Fin r → ℕ) → r ≤ m → r ≤ n → R
  | 0, _, _, _ => 1
  | r+1, g, h, j => T.stay h j ^ g 0 *
      (T.lift h (Nat.le_of_succ_le j) *
        factor r (g ∘ Fin.succ) (Nat.le_of_succ_le h) (Nat.le_of_succ_le j))

theorem walks_front (x : R) (g : Fin k → ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    Front x T.a hm (T.degree k g) (walks (T.transfer x) g) (T.factor k g hm hn) := by
  induction k with
  | zero =>
    constructor
    · intro p
      simp [degree, mass]
    · refine ⟨0, ?_⟩
      simp [degree, factor, base]
  | succ k ih =>
    have h := ih (g ∘ Fin.succ) (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hn)
    have s := T.start_front h hm (Nat.le_of_succ_le hn)
    rw [walks_step]
    exact T.power_front s hn (g 0)

end Steps

section Response

variable [NeZero m]

/-- A return moment of the matrix `L` at vertex `0`. -/
def moment (L : Matrix (Fin m) (Fin m) R) (j : ℕ) : R := (L ^ j) 0 0

/-- A Hankel minor at the row and column times encoded by two gap lists. -/
def hankel (L : Matrix (Fin m) (Fin m) R) (g h : Fin k → ℕ) :
    Matrix (Fin k) (Fin k) R :=
  of fun i j => moment L (time g i + time h j)

theorem hankel_pair (L : Matrix (Fin m) (Fin m) R) (g h : Fin k → ℕ) :
    hankel L g h = (walks Lᵀ g)ᵀ * walks L h := by
  ext i j
  simp only [hankel, of_apply, moment, pow_add, Matrix.mul_apply, walks, transpose_apply,
    ← transpose_pow]

namespace Steps

variable (T : Steps R m n)

/-- Degree and coefficient of the first possible term of any Hankel minor.
The denominator-free identity is valid even if the putative coefficient vanishes. -/
theorem hankel_term (x : R) (g h : Fin k → ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    ∃ z : R, (hankel (T.transfer x) g h).det =
      x ^ (T.rev.degree k g + T.degree k h + 2*base T.a k) *
        (T.rev.factor k g hm hn * T.factor k h hm hn + x ^ 2 * z) := by
  rw [hankel_pair, ← T.rev_transfer]
  exact (T.rev.walks_front x g hm hn).pair (T.walks_front x h hm hn) T.ha

end Steps
end Response

end GradedWalk
