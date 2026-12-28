import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Root locations and strict log-concavity of nonuniform partial hypercombs
Lean 4.19.0 / mathlib v4.19.0. In namespace CombProof see:
* family, extend, number: the finite subset model and the counting function.
* comb_strict: arbitrary real tooth weights >= 0 and spine weights >= 1.
* partial_hypercomb: arbitrary missing teeth; each spine edge has a private vertex.
The upper-half-plane argument uses 7+2i in place of trigonometric estimates.

-/

/-! ## SeriesLC -/

/-! Strict log-concavity of coefficient sequences with interval support.
All nonzero coefficients, including both endpoints, are positive. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace CombProof
open Polynomial Finset

def c (p : ℝ[X]) (i : ℤ) : ℝ := if 0 ≤ i then p.coeff i.toNat else 0

@[simp] lemma c_nat (p : ℝ[X]) (k : ℕ) : c p k = p.coeff k := by simp [c]
lemma c_neg {i : ℤ} (p : ℝ[X]) (hi : i < 0) : c p i = 0 := by
  exact if_neg (not_le.mpr hi)

lemma c_high {i : ℤ} (p : ℝ[X]) (hi : (p.natDegree : ℤ) < i) : c p i = 0 := by
  rw [c, if_pos (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

structure Good (p : ℝ[X]) : Prop where
  pos : ∀ i : ℤ, 0 ≤ i → i ≤ p.natDegree → 0 < c p i
  lc : ∀ i : ℤ, 0 ≤ i → i ≤ p.natDegree → c p (i-1)*c p (i+1) < c p i ^ 2

variable {p q : ℝ[X]}

lemma Good.nz (hp : Good p) : p ≠ 0 := by
  have h := hp.pos 0 (by omega) (by omega)
  intro he
  simp [he,c] at h

lemma Good.nn (hp : Good p) (i : ℤ) : 0 ≤ c p i := by
  by_cases hi : i < 0
  · rw [c_neg p hi]
  by_cases hn : p.natDegree < i
  · rw [c_high p hn]
  exact (hp.pos i (by omega) (by omega)).le

lemma Good.strict (hp : Good p) (k : ℕ) (hk : 1 ≤ k) (hn : k < p.natDegree) :
    p.coeff (k-1) * p.coeff (k+1) < p.coeff k ^ 2 := by
  have h := hp.lc (k:ℤ) (by omega) (by omega)
  rw [← c_nat p (k-1), ← c_nat p (k+1), ← c_nat p k, Nat.cast_sub hk, Nat.cast_add,
      Nat.cast_one]
  exact h

lemma Good.cross (hp : Good p) (i j : ℤ) (hij : i ≤ j) :
    c p (i-1) * c p (j+1) ≤ c p i * c p j := by
  by_cases left : i ≤ 0
  · rw [c_neg p (show i-1<0 by omega), zero_mul]
    exact mul_nonneg (hp.nn _) (hp.nn _)
  by_cases right : (p.natDegree : ℤ) ≤ j
  · rw [c_high p (show (p.natDegree:ℤ)<j+1 by omega), mul_zero]
    exact mul_nonneg (hp.nn _) (hp.nn _)
  have aux (m : ℕ) (k : ℤ) (hm : k = i + (m:ℤ)) (hkj : k ≤ j) :
      c p (i-1) * c p (k+1) ≤ c p i * c p k := by
    induction m generalizing k with
    | zero =>
      have hk : k=i := by omega
      rw [hk, ← sq]
      exact (hp.lc i (by omega) (by omega)).le
    | succ m ih =>
      have prev := ih (k-1) (by omega) (by omega)
      rw [show k-1+1=k by omega] at prev
      have ck := hp.pos k (by omega) (by omega)
      have h1 := mul_le_mul_of_nonneg_right prev (hp.nn (k+1))
      have h2 := mul_le_mul_of_nonneg_left (hp.lc k (by omega) (by omega)).le (hp.nn i)
      apply le_of_mul_le_mul_right _ ck
      linarith only [h1,h2]
  exact aux (j-i).toNat j (by omega) le_rfl

/-- Coefficient multiplication over the same fixed range for all integer indices. -/
lemma c_mul (p q : ℝ[X]) (k : ℤ) :
    c (p*q) k = ∑ r ∈ range (p.natDegree+1), c p r * c q (k - r) := by
  by_cases hk : k < 0
  · rw [c_neg _ hk]
    symm
    exact sum_eq_zero (fun i _ => by rw [c_neg q (show k-i < 0 by omega),mul_zero])
  have h := congrArg (fun f : ℝ[X] => (f*q).coeff k.toNat) (as_sum_range_C_mul_X_pow p)
  change (p*q).coeff k.toNat =
    ((∑ r ∈ range (p.natDegree+1), C (p.coeff r) * X ^ r) * q).coeff k.toNat at h
  rw [c, if_pos (by omega), h, Finset.sum_mul, finset_sum_coeff]
  refine sum_congr rfl ?_
  intro r _
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', c_nat, c]
  by_cases hr : r ≤ k.toNat
  · rw [if_pos hr, if_pos (by omega), show (k-r).toNat = k.toNat-r by omega]
  · rw [if_neg hr, if_neg (by omega)]

lemma c_mul_pad (p q : ℝ[X]) (k : ℤ) :
    c (p*q) k = ∑ r ∈ range (p.natDegree+2), c p r * c q (k - r) := by
  rw [c_mul, sum_range_succ _ (p.natDegree+1), c_high p (i:=↑(p.natDegree+1)) (by omega),
      zero_mul,add_zero]

lemma c_mul_shift (p q : ℝ[X]) (k : ℤ) :
    c (p*q) k = ∑ r ∈ range (p.natDegree+2), c p ((r:ℤ)-1) * c q (k + 1 - r) := by
  rw [c_mul, sum_range_succ' _ (p.natDegree+1),
      c_neg p (i:=(↑(0:ℕ) : ℤ)-1) (by omega), zero_mul, add_zero]
  refine sum_congr rfl ?_
  intro i _
  rw [show (↑(i+1):ℤ)-1=i by omega, show k+1-↑(i+1) = k-↑i by omega]




lemma det_sum (s : Finset ℕ) (a b u v : ℕ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s,
      (a i * b j - a j * b i) * (u i * v j - u j * v i) =
    2 * ((∑ i ∈ s, a i * u i) * (∑ j ∈ s, b j * v j) -
         (∑ i ∈ s, a i * v i) * (∑ j ∈ s, b j * u j)) := by
  calc
    _ = (∑ i ∈ s, a i * u i) * (∑ j ∈ s, b j * v j) -
        (∑ i ∈ s, a i * v i) * (∑ j ∈ s, b j * u j) -
        (∑ i ∈ s, b i * u i) * (∑ j ∈ s, a j * v j) +
        (∑ i ∈ s, b i * v i) * (∑ j ∈ s, a j * u j) := by
      simp only [sum_mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
      ring
    _ = _ := by ring

def D (p : ℝ[X]) (i j : ℤ) := c p i * c p (j-1) - c p j * c p (i-1)

lemma Good.Dnn (hp : Good p) {i j : ℤ} (hij : i ≤ j) : 0 ≤ D p i j := by
  unfold D
  rcases eq_or_lt_of_le hij with e | e
  · subst j; simp
  have h := hp.cross i (j-1) (by omega)
  rw [show j-1+1=j by omega, mul_comm (c p (i-1))] at h
  exact sub_nonneg.mpr h

lemma Good.Dpos (hp : Good p) {i : ℤ} (hl : 0 ≤ i) (hu : i ≤ p.natDegree) :
    0 < D p i (i+1) := by
  unfold D
  rw [show i+1-1=i by omega, ← sq, mul_comm (c p (i+1))]
  exact sub_pos.mpr (hp.lc i hl hu)

lemma D_swap (p : ℝ[X]) (i j : ℤ) : D p i j = -D p j i := by unfold D; ring

lemma Good.mul (hp : Good p) (hq : Good q) : Good (p*q) := by
  have deg := natDegree_mul hp.nz hq.nz
  constructor
  · intro k h0 hdeg
    rw [c_mul]
    have bounds : k ≤ (p.natDegree:ℤ)+q.natDegree := by omega
    let r := min k.toNat p.natDegree
    have rle : r ≤ p.natDegree := min_le_right _ _
    refine sum_pos' (fun i _ => mul_nonneg (hp.nn _) (hq.nn _))
      ⟨r, mem_range.mpr (by omega), ?_⟩
    have pos1 := hp.pos (r:ℤ) (by omega) (by omega)
    have pos2 := hq.pos (k-r) (by unfold r; omega) (by unfold r; omega)
    exact mul_pos pos1 pos2
  · intro k h0 hdeg
    let s := range (p.natDegree + 2)
    have eq :
        ∑ i ∈ s, ∑ j ∈ s, D p i j * D q (k+1-j) (k+1-i) =
        2 * (c (p*q) k ^ 2 - c (p*q) (k-1) * c (p*q) (k+1)) := by
      have hh := det_sum s (fun i => c p i) (fun i => c p (↑i-1))
        (fun i => c q (k-i)) (fun i => c q (k+1-i))
      have hh' (i : ℕ) : k+1-(i:ℤ)-1 = k-i := by omega
      have hh'' (i : ℕ) : k-1+1-(i:ℤ) = k-i := by omega
      simp only [D,hh']
      rw [← mul_comm (c (p*q) (k+1)) (c (p*q) (k-1)), sq]
      conv_rhs =>
        arg 2
        arg 1
        lhs
        rw [c_mul_pad]
      conv_rhs =>
        arg 2
        arg 1
        rhs
        rw [c_mul_shift]
      rw [c_mul_pad p q (k+1), c_mul_shift p q (k-1)]
      simp only [hh'']
      rw [← hh]
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
      ring
    have term (i j : ℕ) : 0 ≤ D p i j * D q (k+1-j) (k+1-i) := by
      rcases le_total i j with ij|ji
      · exact mul_nonneg (hp.Dnn (by omega)) (hq.Dnn (by omega))
      rw [D_swap p, D_swap q,neg_mul_neg]
      exact mul_nonneg (hp.Dnn (by omega)) (hq.Dnn (by omega))
    let r := min k.toNat p.natDegree
    have rle : r ≤ p.natDegree := min_le_right _ _
    have rs : r ∈ s := mem_range.mpr (by omega)
    have rs1 : r+1 ∈ s := mem_range.mpr (by omega)
    have main : 0 < ∑ i ∈ s, ∑ j ∈ s, D p i j * D q (k+1-j) (k+1-i) := by
      refine sum_pos' (fun i _ => sum_nonneg (fun j _ => term i j))
        ⟨r,rs, sum_pos' (fun j _ => term r j) ⟨r+1, rs1, ?_⟩⟩
      rw [Nat.cast_succ, show k+1-(↑r+1)=k-↑r by omega, show k+1-↑r=k-↑r+1 by omega]
      exact mul_pos (hp.Dpos (by omega) (by omega))
        (hq.Dpos (by unfold r; omega) (by unfold r; omega))
    rw [eq] at main
    linarith only [main]

end CombProof
end

/-! ## RootsLC -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace CombProof
open Polynomial

/-- More transparent user-facing condition on the ordinary coefficients. -/
def StrictCoeffs (p : ℝ[X]) : Prop :=
  (∀ k : ℕ, k ≤ p.natDegree → 0 < p.coeff k) ∧
  (∀ k : ℕ, 1 ≤ k → k < p.natDegree →
     p.coeff (k-1)*p.coeff (k+1) < (p.coeff k)^2)

lemma Good.ordinary {p : ℝ[X]} (hp : Good p) : StrictCoeffs p := by
  refine ⟨fun k hk => ?_,hp.strict⟩
  rw [← c_nat]
  exact hp.pos k (by omega) (by omega)

lemma good_of_strict {p : ℝ[X]} (h : StrictCoeffs p) : Good p := by
  constructor
  · intro i hi he
    rw [c,if_pos hi]
    exact h.1 _ (by omega)
  intro i hi he
  have hpos : 0 < c p i := by rw [c,if_pos hi]; exact h.1 _ (by omega)
  by_cases il : i = 0
  · rw [c_neg p (i:=i-1) (by omega), zero_mul]
    exact pow_pos hpos _
  by_cases ih : i = (p.natDegree:ℤ)
  · rw [c_high p (i:=i+1) (by omega),mul_zero]
    exact pow_pos hpos _
  have t := h.2 i.toNat (by omega) (by omega)
  simp only [c, if_pos hi, if_pos (show 0 ≤ i-1 by omega), if_pos (show 0 ≤ i+1 by omega)]
  rw [show (i-1).toNat = i.toNat-1 by omega,show (i+1).toNat = i.toNat+1 by omega]
  exact t

lemma good_const {r : ℝ} (hr : 0 < r) : Good (C r) := by
  apply good_of_strict
  constructor
  · intro i hi
    simp only [natDegree_C] at hi
    simp [show i = 0 by omega, hr]
  · intro i hi hi'
    simp only [natDegree_C] at hi'
    omega

lemma good_linear {r : ℝ} (hr : r < 0) : Good (X - C r) := by
  apply good_of_strict
  constructor
  · intro i hi
    rw [natDegree_X_sub_C] at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> simp [coeff_X,hr]
  · intro i hi hi'
    rw [natDegree_X_sub_C] at hi'
    omega

lemma good_quadratic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b < a^2) :
    Good (X^2 + C a * X + C b) := by
  let p := X^2 + C a * X + C b
  have deg : p.natDegree = 2 := by unfold p; compute_degree!
  have c0 : p.coeff 0 = b := by simp [p,coeff_X_pow]
  have c1 : p.coeff 1 = a := by simp [p,coeff_X_pow,coeff_C_mul]
  have c2 : p.coeff 2 = 1 := by simp [p,coeff_X_pow,coeff_C_mul,coeff_X]
  change Good p
  apply good_of_strict
  constructor
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · rwa [c0]
    · rwa [c1]
    · rw [c2]; norm_num
  · intro i hi he
    have : i=1 := by omega
    subst i
    change p.coeff 0 * p.coeff 2 < p.coeff 1 ^ 2
    rwa [c0,c1,c2,mul_one]

def Sector (p : ℝ[X]) : Prop := ∀ z : ℂ, aeval z p = 0 → 2*z.re < -‖z‖

/-- A real polynomial with positive constant term and all roots strictly
inside the 120-degree wedge centered on the negative real ray. -/
theorem sector_good {p : ℝ[X]} (hc : 0 < p.coeff 0) (hz : Sector p) : Good p := by
  induction nd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : n = 0
    · exact (eq_C_of_natDegree_eq_zero (nd.trans hn)).symm ▸ good_const hc
    have pnz : p ≠ 0 := by intro he; simp [he] at hc
    have deg : 0 < p.natDegree := by omega
    have split (f : ℝ[X]) (fg : Good f) (fd : 0 < f.natDegree) (dvd : f ∣ p) : Good p := by
      obtain ⟨q,hq⟩ := dvd
      have qnz : q ≠ 0 := by intro h; simp [hq,h] at pnz
      have less : q.natDegree < n := by
        rw [hq,natDegree_mul fg.nz qnz] at nd
        omega
      have qc : 0 < q.coeff 0 := by
        rw [hq,mul_coeff_zero] at hc
        exact pos_of_mul_pos_right hc (fg.ordinary.1 0 (Nat.zero_le _)).le
      have qz : Sector q := by
        intro z h
        exact hz z (by rw [hq,map_mul,h,mul_zero])
      rw [hq]
      exact fg.mul (ih q.natDegree less qc qz rfl)
    obtain ⟨z,hr⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
      (natDegree_pos_iff_degree_pos.mp deg).ne'
    have hw := hz z hr
    rcases eq_or_ne z.im 0 with he | he
    · lift z to ℝ using he
      have neg : z < 0 := by
        rw [Complex.ofReal_re] at hw
        linarith [norm_nonneg (z:ℂ)]
      erw [aeval_ofReal] at hr
      rw [RCLike.ofReal_eq_zero] at hr
      exact split (X - C z) (good_linear neg) (by simp) (dvd_iff_isRoot.mpr hr)
    · have nz : z ≠ 0 := by intro hh; simp [hh] at he
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr nz
      have neg : 0 < -(2*z.re) := by linarith
      have hh : ‖z‖ ^ 2 < (-(2*z.re)) ^ 2 :=
        pow_lt_pow_left₀ (by linarith : ‖z‖ < -(2*z.re)) hnz.le (by decide)
      have good := good_quadratic neg (pow_pos hnz 2) hh
      rw [map_neg,neg_mul,← sub_eq_add_neg] at good
      have dg : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)).natDegree = 2 := by compute_degree!
      exact split _ good (by omega) (p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hr he)
end CombProof
end

/-! ## Cone -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace CombProof
open Complex
open scoped ComplexConjugate

/-- A convenient rational choice of rotation and scale. -/
def L : ℂ := 7 + 2*I
def unitAt (w : ℂ) (a : ℝ) : ℂ := 1 + a*w^2

structure Wedge (w : ℂ) : Prop where
  x : 0 < w.re
  y : 0 ≤ w.im
  slope : w.im^2 ≤ 3*w.re^2

lemma exists_wedge {z : ℂ} (zn : z ≠ 0) (zy : 0 ≤ z.im) (zs : -‖z‖ ≤ 2*z.re) :
    ∃ w : ℂ, w^2 = z ∧ Wedge w := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n:=2) (by decide)
  obtain ⟨v,hs,hx⟩ : ∃ v : ℂ, v^2 = z ∧ 0 ≤ v.re := by
    by_cases h : 0 ≤ w.re
    · exact ⟨w,hw,h⟩
    · exact ⟨-w, by rwa [neg_sq], by rw [neg_re]; linarith⟩
  clear hw w
  subst z
  rw [norm_pow,Complex.sq_norm,normSq_apply,pow_two,mul_re] at zs
  rw [pow_two,mul_im] at zy
  have s : v.im^2 ≤ 3*v.re^2 := by nlinarith
  have xp : 0 < v.re := by
    apply lt_of_not_ge
    intro h
    have xz : v.re = 0 := by linarith
    have yz : v.im = 0 := by nlinarith
    have vz : v = 0 := Complex.ext xz yz
    simp [vz] at zn
  have yp : 0 ≤ v.im := by
    apply le_of_not_gt
    intro h
    have := mul_neg_of_pos_of_neg xp h
    nlinarith
  exact ⟨v,rfl,xp,yp,s⟩

variable {w : ℂ} {a b : ℝ}
lemma Wedge.nz (hw : Wedge w) : w ≠ 0 := by
  intro h
  have hp := hw.x
  simp [h] at hp

lemma Wedge.linear (hw : Wedge w) : 4*w.im ≤ 7*w.re := by
  by_contra h
  have p := hw.x
  have e := mul_pos (show 0 < 4*w.im-7*w.re by linarith)
    (show 0 < 4*w.im+7*w.re by linarith)
  nlinarith only [e, hw.slope, sq_nonneg w.re]

lemma Wedge.Ulower (hw : Wedge w) (ha : 0 ≤ a) :
    45 ≤ 45*(unitAt w a).re + 28*(unitAt w a).im := by
  have r1 := mul_le_mul_of_nonneg_right hw.linear hw.y
  have r2 := mul_le_mul_of_nonneg_right hw.linear hw.x.le
  have hh : 0 ≤ 45*(w.re*w.re-w.im*w.im) + 28*(w.re*w.im+w.im*w.re) := by
    nlinarith only [r1,r2,sq_nonneg w.re]
  simp only [unitAt,pow_two,add_re,add_im,one_re,one_im,mul_re,mul_im,ofReal_re,ofReal_im]
  linarith only [mul_nonneg ha hh]

lemma Wedge.Une (hw : Wedge w) (ha : 0 ≤ a) : unitAt w a ≠ 0 := by
  have t := hw.Ulower ha
  intro h; rw [h,zero_re,zero_im] at t; norm_num at t

lemma Wedge.endpoint (hw : Wedge w) (ha : 0 ≤ a) :
    0 < (L / w * (w^2 / unitAt w a)).re := by
  have wn := hw.nz
  have un := hw.Une ha
  rw [show L/w*(w^2/unitAt w a)=L*w/unitAt w a by field_simp; ring, div_re, ← add_div]
  apply div_pos _ (normSq_pos.mpr (hw.Une ha))
  have hp1 : 0 < 7*w.re - 2*w.im := by linarith [hw.x,hw.linear]
  have hp2 : 0 < 7*w.re + 2*w.im := by linarith [hw.x,hw.y]
  have hn : 0 ≤ a*(w.re^2+w.im^2)*(7*w.re+2*w.im) :=
    mul_nonneg (mul_nonneg ha (add_nonneg (sq_nonneg _) (sq_nonneg _))) hp2.le
  norm_num [unitAt,L,pow_two,mul_re,mul_im]
  linarith only [hp1,hn]

lemma Wedge.diag (hw : Wedge w) (hb : 1 ≤ b) :
    6 < (L / w * unitAt w b).re := by
  have hp : 0 < 7*w.re - 2*w.im := by linarith [hw.x,hw.linear]
  have hsq : 0 < normSq w := normSq_pos.mpr hw.nz
  have eq : L / w * unitAt w b = L / w + (b:ℂ)*(L*w) := by
    have := hw.nz
    unfold unitAt; field_simp; ring
  have u : 9 < ((7*w.re+2*w.im)/normSq w) * (7*w.re-2*w.im) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hsq,normSq_apply]
    nlinarith only [hw.slope, sq_pos_of_pos hw.x]
  have s : 6 < (7*w.re+2*w.im)/normSq w + (7*w.re-2*w.im) := by
    by_contra h
    have h1 := mul_le_mul_of_nonneg_right (le_of_not_gt h) hp.le
    nlinarith only [h1,u,sq_nonneg (7*w.re-2*w.im-3)]
  have t := mul_le_mul_of_nonneg_right hb hp.le
  rw [eq,add_re,div_re,← add_div]
  norm_num [L,mul_re,mul_im]
  linarith only [t,s]

lemma L_re : (L^2).re = 45 := by norm_num [L, pow_two, mul_re, mul_im]
lemma L_im : (L^2).im = 28 := by norm_num [L, pow_two, mul_re, mul_im]
lemma L_norm : ‖L^2‖ = 53 := by
  rw [norm_pow, Complex.sq_norm,normSq_apply]
  norm_num [L,mul_re,mul_im]

lemma Wedge.off (hw : Wedge w) (ha : 0 ≤ a) :
    ‖L^2 / unitAt w a‖ ≤ (L^2 / unitAt w a).re + 18 := by
  have u := hw.Ulower ha
  have nn := hw.Une ha
  have pos := norm_pos_iff.mpr nn
  rw [norm_div,L_norm,div_re,L_re,L_im,← add_div, normSq_eq_norm_sq]
  have non : ‖unitAt w a‖ ≠ 0 := ne_of_gt pos
  field_simp
  rw [le_div_iff₀ (pow_pos pos 2), pow_two, ← mul_assoc, div_mul_cancel₀ _ non]
  nlinarith only [u,sq_nonneg (36*‖unitAt w a‖ - 53)]

/-- This is the scalar Schur complement estimate. -/
lemma off_div {d r : ℂ} (hd : ‖d‖ ≤ d.re + 18) (hr : 3 < r.re) :
    -3 < (d/r).re := by
  have rn : r ≠ 0 := by intro e; rw [e,zero_re] at hr; norm_num at hr
  have h1 : ‖conj r * (d/r)‖ = ‖d‖ := by
    rw [norm_mul,norm_conj,norm_div]
    field_simp
  have h2 := Complex.abs_re_le_norm (conj r * (d/r))
  rw [h1,mul_re,conj_re,conj_im] at h2
  have h3 := congrArg Complex.re (show r*(d/r)=d by field_simp)
  rw [mul_re] at h3
  by_contra hbad
  have h4 := mul_le_mul_of_nonneg_left (le_of_not_gt hbad)
    (show 0 ≤ r.re by linarith)
  linarith only [(abs_le.mp h2).1,h3,h4,hr,hd]

end CombProof
end

/-! ## CombCore -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace CombProof
open Polynomial
open scoped ComplexConjugate

/-- x counts sets excluding the last spine point; y counts those including it. -/
structure Invariant (w x y : ℂ) : Prop where
  ne : x ≠ 0
  finish : x + y ≠ 0
  bound : -3 < (L/w*(y/x)).re

variable {w x y : ℂ} {a b : ℝ}
lemma start_inv (h : Wedge w) (ha : 0 ≤ a) :
    Invariant w (unitAt w a) (w^2) := by
  refine ⟨h.Une ha, ?_, by linarith [h.endpoint ha]⟩
  have eq : unitAt w a + w^2 = unitAt w (a+1) := by
    simp only [unitAt, Complex.ofReal_add, Complex.ofReal_one]; ring
  rw [eq]
  exact h.Une (by linarith)

/-- A forward step of the two-state transfer. -/
lemma extend_inv (h : Wedge w) (ha : 0 ≤ a) (hb : 1 ≤ b) (v : Invariant w x y) :
    Invariant w (unitAt w a * (unitAt w b * x + y)) (w^2*x) := by
  let R := unitAt w b + y/x
  have hw := h.nz
  have he := h.Une ha
  have hx := v.ne
  have e : 3 < (L/w * R).re := by
    unfold R
    rw [mul_add,Complex.add_re]
    linarith only [h.diag hb, v.bound]
  have nz : L/w * R ≠ 0 := by
    intro hh; rw [hh, Complex.zero_re] at e; norm_num at e
  have rne : R ≠ 0 := right_ne_zero_of_mul nz
  have lne : L ≠ 0 := by
    intro he; rw [he,zero_div,zero_mul] at nz; exact nz rfl
  have eq : unitAt w b*x+y = R*x := by
    unfold R; rw [add_mul,div_mul_cancel₀ _ hx]
  rw [eq]
  refine ⟨mul_ne_zero he (mul_ne_zero rne hx),?_,?_⟩
  · have ep : 0 < (L/w * (R + w^2 / unitAt w a)).re := by
      rw [mul_add,Complex.add_re]; linarith only [h.endpoint ha,e]
    have ps : R + w^2 / unitAt w a ≠ 0 := by
      intro hm; rw [hm,mul_zero,Complex.zero_re] at ep; exact (lt_irrefl _) ep
    rw [show unitAt w a * (R*x) + w^2*x =
        unitAt w a * x * (R + w^2/unitAt w a) by field_simp; ring]
    exact mul_ne_zero (mul_ne_zero he hx) ps
  · have eq2 : L/w * (w^2*x / (unitAt w a * (R*x))) =
        (L^2 / unitAt w a) / (L/w * R) := by field_simp; ring
    rw [eq2]
    exact off_div (h.off ha) e

def lin (t : ℝ) : ℝ[X] := 1 + C t * X

/-- A right-to-left construction. Each pair (b,a) adds a spine hyperedge
with b private vertices and a tooth with a new vertices. Zero means no tooth. -/
def transfer (a₀ : ℝ) : List (ℝ × ℝ) → (ℝ[X] × ℝ[X])
  | [] => (lin a₀,X)
  | (b,a)::l =>
      let (A,B) := transfer a₀ l
      (lin a * (lin b * A + B), X * A)

def comb (a₀ : ℝ) (l : List (ℝ × ℝ)) : ℝ[X] :=
  (transfer a₀ l).1 + (transfer a₀ l).2

lemma ev_lin (a : ℝ) (w : ℂ) : aeval (w^2) (lin a) = unitAt w a := by
  simp [lin,unitAt]

theorem transfer_inv (hw : Wedge w) (h0 : 0 ≤ a)
    (l : List (ℝ × ℝ)) (hl : ∀ t ∈ l, 1 ≤ t.1 ∧ 0 ≤ t.2) :
    Invariant w (aeval (w^2) (transfer a l).1) (aeval (w^2) (transfer a l).2) := by
  induction l with
  | nil =>
    simp only [transfer, ev_lin, aeval_X]
    exact start_inv hw h0
  | cons t l ih =>
    rcases t with ⟨s,t⟩
    have ht := hl (s,t) (by simp)
    have rec := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    simp only [transfer,map_mul,map_add,ev_lin,aeval_X]
    exact extend_inv hw ht.2 ht.1 rec

theorem comb_const (a : ℝ) (l : List (ℝ × ℝ)) : (comb a l).coeff 0 = 1 := by
  have t : (transfer a l).1.coeff 0 = 1 ∧ (transfer a l).2.coeff 0 = 0 := by
    induction l with
    | nil => simp [transfer,lin,mul_coeff_zero]
    | cons t l ih =>
      rcases t with ⟨b,c'⟩
      simp [transfer,lin,mul_coeff_zero,ih.1,ih.2]
  simp [comb,t.1,t.2]

theorem comb_sector (h0 : 0 ≤ a)
    (l : List (ℝ × ℝ)) (hl : ∀ t ∈ l, 1 ≤ t.1 ∧ 0 ≤ t.2) : Sector (comb a l) := by
  have upper (z : ℂ) (nz : z ≠ 0) (zi : 0 ≤ z.im) (hr : aeval z (comb a l) = 0) :
      2*z.re < -‖z‖ := by
    apply lt_of_not_ge
    intro hz
    obtain ⟨w, rfl, hw⟩ := exists_wedge nz zi hz
    rw [comb,map_add] at hr
    exact (transfer_inv hw h0 l hl).finish hr
  intro z hz
  have hn : z ≠ 0 := by
    intro h
    subst z
    have ez : aeval (0:ℂ) (comb a l) = 1 := by
      rw [aeval_def,eval₂_at_zero,comb_const,map_one]
    exact zero_ne_one (hz.symm.trans ez)
  rcases le_total 0 z.im with hi | hi
  · exact upper z hn hi hz
  · have hc : aeval (conj z) (comb a l) = 0 := by
      rw [aeval_conj,hz,map_zero]
    have hn' : conj z ≠ 0 := by simpa
    have hv := upper (conj z) hn' (by simp [hi]) hc
    simpa using hv

/-- The weighted theorem. This gives all the strict coefficient inequalities. -/
theorem comb_strict (h0 : 0 ≤ a)
    (l : List (ℝ × ℝ)) (hl : ∀ t ∈ l, 1 ≤ t.1 ∧ 0 ≤ t.2) :
    StrictCoeffs (comb a l) :=
  (sector_good (by rw [comb_const]; norm_num) (comb_sector h0 l hl)).ordinary

end CombProof
end

/-! ## Configs -/

/-! Finite point-set model of hypercombs.
Each new vertex is represented by exactly one Boolean or one member of
a private finite block. We enumerate all subsets before imposing the
at-most-one test on each hyperedge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace CombProof
open Polynomial Finset Classical

/-- Number of selected elements in a one-point block. -/
def flag : Bool → ℕ
 | false => 0
 | true => 1

abbrev Block (a : ℕ) := Finset (Fin a)

structure Family where
  Space : Type
  fin : Fintype Space
  valid : Space → Prop
  last : Space → Bool
  weight : Space → ℕ

attribute [instance] Family.fin

def base (a : ℕ) : Family where
  Space := Bool × Block a
  fin := inferInstanceAs (Fintype (Bool × Block a))
  valid u := flag u.1 + u.2.card ≤ 1
  last := Prod.fst
  weight u := flag u.1 + u.2.card

/-- A choice of the new spine vertex, a subset of new tooth vertices,
a subset of new private spine-edge vertices, and a previous subset.
The two additional tests refer to the new tooth and spine edge. -/
def extend (G : Family) (b a : ℕ) : Family where
  Space := Bool × Block a × Block b × G.Space
  fin := inferInstanceAs (Fintype (Bool × Block a × Block b × G.Space))
  valid u := G.valid u.2.2.2 ∧
    flag u.1 + u.2.1.card ≤ 1 ∧
    flag u.1 + u.2.2.1.card + flag (G.last u.2.2.2) ≤ 1
  last := Prod.fst
  weight u := flag u.1 + u.2.1.card + u.2.2.1.card + G.weight u.2.2.2

def family (a₀ : ℕ) : List (ℕ × ℕ) → Family
 | [] => base a₀
 | (b,a)::l => extend (family a₀ l) b a

def part (G : Family) (i : Bool) (u : G.Space) : ℝ[X] :=
  if G.valid u ∧ G.last u = i then X^(G.weight u) else 0

def piece (G : Family) (i : Bool) : ℝ[X] := ∑ u, part G i u
def enumerator (G : Family) : ℝ[X] := ∑ u : G.Space, if G.valid u then X^(G.weight u) else 0
def number (G : Family) (k : ℕ) : ℕ :=
  (univ.filter (fun u : G.Space => G.valid u ∧ G.weight u = k)).card

lemma enumerator_coeff (G : Family) (k : ℕ) :
    (enumerator G).coeff k = (number G k : ℝ) := by
  rw [enumerator,finset_sum_coeff,number,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hv : G.valid u <;> simp [hv, coeff_X_pow, eq_comm]

lemma split_piece (G : Family) : enumerator G = piece G false + piece G true := by
  rw [enumerator,piece,piece,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro u _
  cases he : G.last u <;> simp [part,he]

def single {a : ℕ} (u : Block a) : ℝ[X] := if u.card ≤ 1 then X^u.card else 0
def emptyW {a : ℕ} (u : Block a) : ℝ[X] := if u.card = 0 then 1 else 0

lemma sum_single (a : ℕ) : ∑ u : Block a, single u = lin a := by
  have cut (k : ℕ) : (univ.filter (fun u : Block a => u.card = k)) =
      powersetCard k (univ : Block a) := by
    ext u; simp [mem_powersetCard]
  have sp (u : Block a) : single u =
      (if u.card = 0 then 1 else 0) + (if u.card = 1 then (X:ℝ[X]) else 0) := by
    unfold single
    by_cases h0 : u.card = 0
    · simp [h0]
    by_cases h1 : u.card = 1
    · simp [h1]
    simp [h0,h1, show ¬ u.card ≤ 1 by omega]
  simp only [sp,sum_add_distrib,←sum_filter,cut,sum_const,card_powersetCard]
  simp [lin,nsmul_eq_mul]

lemma sum_empty (a : ℕ) : ∑ u : Block a, emptyW u = 1 := by
  simp [emptyW,card_eq_zero]

lemma base_piece (a : ℕ) :
    piece (base a) false = lin a ∧ piece (base a) true = X := by
  have e (u : Block a) : (if 1+u.card ≤ 1 then (X:ℝ[X])^(1+u.card) else 0) =
      emptyW u * X := by
    by_cases h0 : u.card = 0
    · simp [h0,emptyW]
    · simp [emptyW,h0, show ¬ 1+u.card ≤ 1 by omega]
  constructor
  · change (∑ u : Bool × Block a, part (base a) false u) = _
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simpa [part,base,flag,single] using sum_single a
  · change (∑ u : Bool × Block a, part (base a) true u) = _
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [part,base,flag,Bool.false_eq_true, and_false, and_true, if_false,
      Finset.sum_const_zero,add_zero,e,←sum_mul,sum_empty,one_mul]

lemma efalse (G : Family) {a b : ℕ} (u : Block a) (v : Block b) (t : G.Space) :
    part (extend G b a) false (false,u,v,t) =
    single u * single v * part G false t + single u * emptyW v * part G true t := by
  cases he : G.last t
  · simp [part,extend,he,flag,single]
    split_ifs <;> first | (simp [pow_add] ; done) | (exfalso; tauto)
  · have hb : v.card + 1 ≤ 1 ↔ v.card = 0 := by omega
    simp only [part,extend,he,flag,single,emptyW,zero_add,hb,and_true,Bool.true_eq_false,
               and_false,if_false,mul_zero,zero_add]
    by_cases h0 : v.card = 0
    · simp [h0,pow_add]
      split_ifs <;> first | (simp; done) | (exfalso; tauto)
    · simp [h0]

lemma etrue (G : Family) {a b : ℕ} (u : Block a) (v : Block b) (t : G.Space) :
    part (extend G b a) true (true,u,v,t) =
    emptyW u * emptyW v * (X * part G false t) := by
  have ha : 1+u.card ≤ 1 ↔ u.card = 0 := by omega
  have hb : 1+v.card ≤ 1 ↔ v.card = 0 := by omega
  have hc : ¬1+v.card+1 ≤ 1 := by omega
  cases he : G.last t
  · simp only [part,extend,he,flag,emptyW,ha,add_zero,hb,and_true]
    by_cases h0 : u.card = 0
    · by_cases h1 : v.card = 0
      · simp [h0,h1,pow_add]
      · simp [h1]
    · simp [h0]
  · simp [part,extend,he,flag,hc]




lemma x01 (G : Family) {a b : ℕ} (u : Block a) (v : Block b) (t : G.Space)
    (i j : Bool) (h : j ≠ i) : part (extend G b a) i (j,u,v,t) = 0 := by
  simp [part,extend,h]

lemma extend_piece (G : Family) (b a : ℕ) :
    piece (extend G b a) false = lin a * (lin b * piece G false + piece G true) ∧
    piece (extend G b a) true = X * piece G false := by
  constructor
  · change (∑ u : Bool × Block a × Block b × G.Space, part (extend G b a) false u) = _
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Fintype.sum_prod_type,x01 G _ _ _ false true (by decide),efalse,
      sum_const_zero,zero_add,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      sum_single,sum_empty,one_mul,mul_one,piece]
    ring
  · change (∑ u : Bool × Block a × Block b × G.Space, part (extend G b a) true u) = _
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Fintype.sum_prod_type,x01 G _ _ _ true false (by decide),etrue,
      sum_const_zero,add_zero,← Finset.mul_sum,← Finset.sum_mul,
      sum_empty,one_mul,mul_one,piece]

def weights (l : List (ℕ × ℕ)) : List (ℝ × ℝ) :=
  l.map (fun t => (↑t.1,↑t.2))

theorem piece_formula (a : ℕ) (l : List (ℕ × ℕ)) :
    piece (family a l) false = (transfer a (weights l)).1 ∧
    piece (family a l) true = (transfer a (weights l)).2 := by
  induction l with
  | nil => exact base_piece _
  | cons t l ih =>
    rcases t with ⟨b,r⟩
    rw [family, (extend_piece _ _ _).1, (extend_piece _ _ _).2, ih.1, ih.2]
    exact ⟨rfl,rfl⟩

theorem polynomial_formula (a : ℕ) (l : List (ℕ × ℕ)) :
    enumerator (family a l) = comb a (weights l) := by
  rw [split_piece,(piece_formula _ _).1,(piece_formula _ _).2,comb]

/-- Finite-subset verification of strict log-concavity for arbitrary partial
hypercombs having at least one private vertex on every spine edge. -/
theorem partial_hypercomb (a : ℕ) (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, 1 ≤ p.1) :
    StrictCoeffs (enumerator (family a l)) := by
  rw [polynomial_formula]
  apply comb_strict (by positivity)
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  simp only
  exact ⟨by exact_mod_cast h p hp, Nat.cast_nonneg _⟩

theorem count_strict (G : Family) (hg : StrictCoeffs (enumerator G))
    (k : ℕ) (hk : 1 ≤ k) (hnext : 0 < number G (k+1)) :
    number G (k-1) * number G (k+1) < (number G k)^2 := by
  have ne : (enumerator G).coeff (k+1) ≠ 0 := by
    rw [enumerator_coeff]; positivity
  have h := hg.2 k hk (le_natDegree_of_ne_zero ne)
  simp only [enumerator_coeff] at h
  exact_mod_cast h

end CombProof
end

/-! ## CombEnd -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace CombProof
open Polynomial
def Unimodal (f : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, (∀ k, k < m → f k ≤ f (k+1)) ∧ (∀ k, m ≤ k → f (k+1) ≤ f k)

lemma unimodal_of_strict (G : Family) (h : StrictCoeffs (enumerator G)) :
    Unimodal (number G) := by
  have existsDrop : ∃ m, number G (m+1) ≤ number G m := by
    let d := (enumerator G).natDegree
    refine ⟨d, ?_⟩
    have hz : (enumerator G).coeff (d+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
    rw [enumerator_coeff] at hz
    have eq : number G (d+1) = 0 := by exact_mod_cast hz
    omega
  refine ⟨Nat.find existsDrop, ?_, ?_⟩
  · intro k hk
    exact (lt_of_not_ge (Nat.find_min existsDrop hk)).le
  · intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact Nat.find_spec existsDrop
    | succ k _ ih =>
      by_contra hb
      have hn : 0 < number G (k+1+1) := by omega
      have ineq := count_strict G h (k+1) (Nat.succ_le_succ (Nat.zero_le k)) hn
      rw [Nat.add_sub_cancel, pow_two] at ineq
      exact (not_lt.mpr (Nat.mul_le_mul ih (le_of_not_ge hb))) ineq

end CombProof
end

#print axioms CombProof.comb_sector
#print axioms CombProof.comb_strict
#print axioms CombProof.partial_hypercomb
