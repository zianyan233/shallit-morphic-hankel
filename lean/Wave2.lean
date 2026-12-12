import Mathlib

/-! Exact Mahler equations for the Shallit word. -/
noncomputable section
namespace Mahler
open PowerSeries
set_option maxHeartbeats 800000
-- Same indexing and word definition as in the first wave.
def fstL (c : ℕ) := if c == 2 then 2 else if c == 4 then 3 else 1
def sndL (c : ℕ) := if c == 2 then 3 else if c == 3 then 4 else 2

def w : ℕ → ℕ
  | 0 => 1
  | n+1 => if (n+1)%2 = 0 then fstL (w ((n+1)/2)) else sndL (w ((n+1)/2))
termination_by n => n

@[simp] theorem w_even (n : ℕ) : w (2*n) = fstL (w n) := by
  cases n with
  | zero => rw [Nat.mul_zero, w]; rfl
  | succ n =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, w, if_pos (by omega)]
    rw [show (2*n+1+1)/2 = n+1 by omega]

@[simp] theorem w_odd (n : ℕ) : w (2*n+1) = sndL (w n) := by
  rw [w, if_neg (by omega), show (2*n+1)/2 = n by omega]

theorem w_range (n : ℕ) : 1 ≤ w n ∧ w n ≤ 4 := by
  cases n with
  | zero => rw [w]; omega
  | succ n =>
    rw [w]
    unfold fstL sndL
    split_ifs <;> omega

section System
variable {R : Type*} [CommRing R]
local notation "D" => expand 2 (by decide)
def series (a : ℕ → R) := PowerSeries.mk (fun n => a (w n))

theorem sections (a : ℕ → R) :
    series a = D (series (a ∘ fstL)) + X * D (series (a ∘ sndL)) := by
  apply PowerSeries.ext
  intro n
  simp only [map_add, series, coeff_mk]
  cases n with
  | zero =>
    simp [coeff_expand, coeff_mk, show w 0 = 1 by rw [w]]
    rfl
  | succ n =>
    rw [coeff_succ_X_mul, coeff_expand, coeff_expand]
    by_cases he : 2 ∣ n
    · rw [if_pos he, if_neg (by omega), zero_add, coeff_mk, Function.comp_apply,
        ← w_odd, show 2*(n/2)+1 = n+1 by omega]
    · rw [if_neg he, if_pos (by omega), add_zero, coeff_mk, Function.comp_apply,
        ← w_even, show 2*((n+1)/2) = n+1 by omega]

variable (R) in
def I (i : ℕ) : PowerSeries R := series fun c => if c = i then 1 else 0
variable (R) in
def U : PowerSeries R := I R 1 + I R 3
variable (R) in
def J : PowerSeries R := series fun _ => 1
variable (R) in
def F : PowerSeries R := series fun c => c

variable (R)
theorem geo : (1-X) * J R = 1 := by
  rw [sub_mul, one_mul]
  ext n
  cases n with
  | zero => simp [J,series, constantCoeff_mk]
  | succ n => rw [map_sub, coeff_succ_X_mul]; simp [J,series,coeff_one]

theorem indicators :
    I R 1 = D (I R 1 + I R 3) ∧
    I R 2 = D (I R 2) + X * D (I R 1 + I R 4) ∧
    I R 3 = D (I R 4) + X * D (I R 2) ∧
    I R 4 = X * D (I R 3) := by
  have fib (j : ℕ) : I R j =
      D (series (fun c => if fstL c = j then 1 else 0)) +
      X * D (series (fun c => if sndL c = j then 1 else 0)) :=
    sections (fun c => if c = j then (1:R) else 0)
  have aux : (∀ j, j ≤ 4 →
      series (R:=R) (fun c => if fstL c = j then 1 else 0) =
        (if j = 1 then I R 1 + I R 3 else if j = 2 then I R 2
          else if j = 3 then I R 4 else 0) ∧
      series (R:=R) (fun c => if sndL c = j then 1 else 0) =
        (if j = 2 then I R 1 + I R 4 else if j = 3 then I R 2
          else if j = 4 then I R 3 else 0)) := by
    intro j hj
    constructor <;> ext n <;> obtain ⟨l,h⟩ := w_range n <;>
      interval_cases j <;> simp [I, series] <;>
      interval_cases he : w n <;> simp [fstL, sndL]
  refine ⟨?_,?_,?_,?_⟩
  · simpa [(aux 1 (by decide)).1, (aux 1 (by decide)).2] using fib 1
  · simpa [(aux 2 (by decide)).1, (aux 2 (by decide)).2] using fib 2
  · simpa [(aux 3 (by decide)).1, (aux 3 (by decide)).2] using fib 3
  · simpa [(aux 4 (by decide)).1, (aux 4 (by decide)).2] using fib 4

theorem partition : I R 2 = J R - U R - I R 4 := by
  ext n
  simp only [I, J, U, map_add, map_sub, series, coeff_mk]
  obtain ⟨l,h⟩ := w_range n
  interval_cases he : w n <;> simp

theorem projection :
    F R = 2 * J R + U R + 2 * (X-1) * D (U R) - 2 * X * D (D (U R)) := by
  have aux : F R = 2 * J R + U R - 2 * I R 1 + 2 * I R 4 := by
    ext n
    simp only [two_mul, F, J, U, I, series, map_add, map_sub, coeff_mk]
    obtain ⟨l,h⟩ := w_range n
    interval_cases he : w n <;> simp <;> ring
  obtain ⟨h1,_,_,h4⟩ := indicators R
  have h3 : I R 3 = U R - D (U R) := by unfold U; rw [← h1]; ring
  change I R 1 = D (U R) at h1
  rw [aux, h4, h3, h1, map_sub]
  ring

theorem scalar :
    U R = X * D (J R) + (1-X) *
      (D (U R) + X^2 * D (D (U R)) - X^2 * D (D (D (U R)))) := by
  obtain ⟨h1,_,h3,h4⟩ := indicators R
  have e : I R 3 = U R - D (U R) := by unfold U; rw [← h1]; ring
  change I R 1 = D (U R) at h1
  calc
    _ = D (U R) + D (I R 4) + X * D (I R 2) := by rw [← h1, add_assoc, ← h3]; rfl
    _ = _ := by rw [partition, h4, e]; simp only [map_sub,map_mul,expand_X]; ring

end System

abbrev K := ZMod 2
theorem square (f : PowerSeries K) : expand 2 (by decide) f = f^2 := by
  have h : frobenius K 2 = RingHom.id K := by
    ext a
    revert a
    decide
  have e := MvPowerSeries.map_frobenius_expand (σ:=Unit) (R:=K) (f:=f) 2 (by decide)
  rw [h,MvPowerSeries.map_id] at e
  exact e

theorem octic :
    (1-X^2) * F K = X + (1-X^2) * (1-X) *
      (F K ^ 2 + X^2 * F K ^ 4 - X^2 * F K ^ 8) := by
  have h2 : (2 : PowerSeries K) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (PowerSeries.C (R:=K)) (show (2:K) = 0 by decide)
  have f : F K = U K := by simpa [h2] using projection K
  have g := congrArg (expand 2 (by decide)) (geo K)
  simp only [map_mul,map_sub,map_one,expand_X] at g
  have e := congrArg (fun t => (1-X^2) * t) (scalar K)
  rw [f]
  simp only [mul_add, ← mul_assoc] at e
  have gg : (1-X^2) * X * expand 2 (by decide) (J K) = X := by
    rw [mul_comm _ X, mul_assoc, g, mul_one]
  rw [gg] at e
  simp only [square] at e
  convert e using 1
  ring
#print axioms indicators
#print axioms projection
#print axioms scalar
#print axioms octic
end Mahler

/-!
Block contraction for moments over a commutative ring.
A monic orthogonal polynomial P of degree d and a polynomial C dual to
X^(d-1) give an infinite sequence of projected residuals. These turn the
Schur complement into another Hankel matrix by unitriangular operations.
-/

namespace Contract
open Finset Matrix
set_option maxHeartbeats 600000
variable {R : Type*} [CommRing R]

def H (u : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  .of fun i j => u (i.val+j.val)

def MonicRow (u : ℕ → R) (d : ℕ) (v : ℕ → R) : Prop :=
  ∃ a : ℕ → R, ∀ t, v t = u (d+t) + ∑ k ∈ range d, a k * u (k+t)

lemma basic (u : ℕ → R) (d : ℕ) : MonicRow u d (fun t => u (d+t)) :=
  ⟨fun _ => 0, by simp⟩

lemma shiftAdd {u v : ℕ → R} {d e : ℕ} (h : MonicRow u d v) (he : e ≤ d+1)
    (b : ℕ → R) :
    MonicRow u (d+1) (fun t => v (t+1) + ∑ k ∈ range e, b k * u (k+t)) := by
  obtain ⟨a,ha⟩ := h
  let c (k : ℕ) : R := if k = 0 then 0 else a (k-1)
  refine ⟨fun k => c k + if k < e then b k else 0, fun t => ?_⟩
  have s : (∑ k ∈ range (d+1), c k * u (k+t)) =
      ∑ k ∈ range d, a k * u (k+(t+1)) := by
    rw [sum_range_succ']
    simp only [c, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, zero_mul, add_zero]
    exact sum_congr rfl fun k _ => by rw [show k+1+t=k+(t+1) by omega]
  have r : (∑ k ∈ range (d+1), (if k < e then b k else 0) * u (k+t)) =
      ∑ k ∈ range e, b k * u (k+t) := by
    simp only [ite_mul,zero_mul,← sum_filter]
    have eq : (range (d+1)).filter (fun k => k < e) = range e := by ext; simp; omega
    rw [eq]
  simp only [ha,add_mul,sum_add_distrib,s,r]
  rw [show d+1+t=d+(t+1) by omega, add_assoc]

lemma triangular {u : ℕ → R} {v : ℕ → ℕ → R} (h : ∀ i, MonicRow u i (v i))
    (n : ℕ) :
    (Matrix.of fun (i j : Fin n) => v i.val j.val).det = (H u n).det := by
  unfold MonicRow at h
  choose a ha using h
  let T : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
    if j.val < i.val then a i.val j.val else if i=j then 1 else 0
  have ht : T.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    simp [T,show ¬j < i by omega,show i ≠ j by intro e; subst j; omega]
  have hd : T.det = 1 := by rw [det_of_isLowerTriangular T ht]; simp [T]
  have eq : (Matrix.of fun (i j : Fin n) => v i.val j.val) = T * H u n := by
    ext i j
    rw [of_apply, ha, mul_apply]
    have term (k : Fin n) :
        T i k * H u n k j =
        (if i=k then u (i.val+j.val) else 0) +
        (if k.val < i.val then a i.val k.val * u (k.val+j.val) else 0) := by
      by_cases e : i=k
      · subst k; simp [T,H]
      · simp [T,H,e,ite_mul]
    simp only [term, sum_add_distrib,sum_ite_eq, mem_univ, if_true]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      if k < i.val then a i.val k * u (k+j.val) else 0)]
    rw [← sum_filter]
    have f : (range n).filter (fun k => k < i.val) = range i.val := by ext; simp; omega
    rw [f]
  rw [eq,det_mul,hd,one_mul]

variable (u : ℕ → R) (d : ℕ) (a c : ℕ → R)
def tap (t : ℕ) : R := ∑ k ∈ range d, c k * u (k+t)
def row : ℕ → ℕ → R
  | 0, t => u (d+t) + tap u d a t
  | j+1, t => row j (t+1) - row j d * tap u d c t

def tail (j : ℕ) := row u d a c j d

lemma row_monic (j : ℕ) : MonicRow u (d+j) (row u d a c j) := by
  induction j with
  | zero => exact ⟨a,fun t => by rw [row,Nat.add_zero]; rfl⟩
  | succ j ih =>
    have e := shiftAdd ih (show d ≤ d+j+1 by omega) (fun k => -(tail u d a c j) * c k)
    simp only [tail, mul_assoc, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, ← sub_eq_add_neg] at e
    rw [show d+(j+1) = d+j+1 by omega]
    convert e using 1
    funext t
    rw [row]; rfl

lemma row_orthogonal
    (ha : ∀ t < d, u (d+t) + tap u d a t = 0)
    (hc : ∀ t < d, tap u d c t = if t+1=d then 1 else 0)
    (j t : ℕ) (ht : t < d) : row u d a c j t = 0 := by
  induction j generalizing t with
  | zero => rw [row,ha t ht]
  | succ j ih =>
    rw [row,hc t ht]
    split
    · next h => rw [h,mul_one,sub_self]
    · rw [ih _ (by omega),mul_zero,sub_self]

lemma col_monic (l : ℕ) :
    MonicRow (tail u d a c) l (fun j => row u d a c j (d+l)) := by
  induction l with
  | zero => simpa only [Nat.zero_add,Nat.add_zero,tail] using basic (tail u d a c) 0
  | succ l ih =>
    have h := shiftAdd ih (show 1 ≤ l+1 by omega) (fun _ => tap u d c (d+l))
    simp only [sum_range_one,Nat.zero_add,tail] at h
    convert h using 1
    funext j
    rw [row,show d+(l+1)=d+l+1 by omega]
    ring

theorem contract
    (ha : ∀ t < d, u (d+t) + tap u d a t = 0)
    (hc : ∀ t < d, tap u d c t = if t+1=d then 1 else 0)
    (n : ℕ) :
    (H u (d+n)).det = (H u d).det * (H (tail u d a c) n).det := by
  let rows (i t : ℕ) := if i < d then u (i+t) else row u d a c (i-d) t
  have mon (i : ℕ) : MonicRow u i (rows i) := by
    by_cases h : i < d
    · simpa only [rows,h,if_true] using basic u i
    · simpa only [rows,h,if_false, Nat.add_sub_of_le (le_of_not_gt h)] using
        row_monic u d a c (i-d)
  let M := Matrix.of fun (i j : Fin (d+n)) => rows i.val j.val
  let e : Fin d ⊕ Fin n ≃ Fin (d+n) := finSumFinEquiv
  let B := Matrix.of fun (i : Fin d) (j : Fin n) => u (i.val+(d+j.val))
  let D := Matrix.of fun (i j : Fin n) => row u d a c i.val (d+j.val)
  have eq : M.submatrix e e = fromBlocks (H u d) B 0 D := by
    ext i j
    cases i <;> cases j <;>
      simp [M,e,H,B,D,rows,row_orthogonal u d a c ha hc]
  have ht : Dᵀ.det = (H (tail u d a c) n).det := triangular (col_monic u d a c) n
  rw [det_transpose] at ht
  rw [← triangular mon,← det_submatrix_equiv_self e]
  change (M.submatrix e e).det = _
  rw [eq,det_fromBlocks_zero₂₁,ht]

theorem convolution (i j : ℕ) :
    row u d a c j (d+i) = tail u d a c (i+j) +
      ∑ k ∈ range i, tail u d a c (j+k) * tap u d c (d+(i-1-k)) := by
  induction i generalizing j with
  | zero => simp [tail]
  | succ i ih =>
    rw [sum_range_succ', Nat.add_sub_cancel,Nat.add_zero]
    have step : (∑ k ∈ range i, tail u d a c (j+(k+1)) * tap u d c (d+(i-(k+1)))) =
        ∑ k ∈ range i, tail u d a c (j+1+k) * tap u d c (d+(i-1-k)) := by
      apply sum_congr rfl; intro k _
      rw [show j+(k+1)=j+1+k by omega,show i-(k+1)=i-1-k by omega]
    rw [step]
    rw [show i+1+j=i+(j+1) by omega,← add_assoc (tail _ _ _ _ _),← ih, row]
    simp only [tail,Nat.sub_zero,Nat.add_zero,sub_add_cancel,Nat.add_assoc]


lemma solvable (h : IsUnit (H u d).det) (b : ℕ → R) :
    ∃ f : ℕ → R, ∀ t < d, tap u d f t = b t := by
  let y (i : Fin d) := b i.val
  let x := (H u d)⁻¹ *ᵥ y
  have eq : (H u d) *ᵥ x = y := by
    unfold x; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]
  let f (i : ℕ) := if hi : i < d then x ⟨i,hi⟩ else 0
  refine ⟨f, fun t ht => ?_⟩
  unfold tap
  rw [← Fin.sum_univ_eq_sum_range]
  have et := congrFun eq ⟨t,ht⟩
  change (∑ j : Fin d, u (t+j.val) * x j) = b t at et
  rw [← et]
  apply sum_congr rfl
  intro i _
  simp [f, i.isLt, mul_comm, Nat.add_comm]

theorem unit_step (h : IsUnit (H u d).det) :
    ∃ A C : ℕ → R, (∀ t < d, u (d+t) + tap u d A t = 0) ∧
      (∀ t < d, tap u d C t = if t+1=d then 1 else 0) ∧
      ∀ n, (H u (d+n)).det = (H u d).det * (H (tail u d A C) n).det := by
  obtain ⟨A,hA⟩ := solvable u d h (fun t => -u (d+t))
  obtain ⟨C,hC⟩ := solvable u d h (fun t => if t+1=d then 1 else 0)
  have ha : ∀ t < d, u (d+t) + tap u d A t = 0 := fun t ht => by rw [hA _ ht,add_neg_cancel]
  exact ⟨A,C,ha,hC,contract _ _ _ _ ha hC⟩

#print axioms contract
#print axioms convolution
#print axioms unit_step
end Contract

namespace Parity
open Matrix Finset
open Mahler (w w_range w_even w_odd fstL sndL)
open Contract (H)
set_option maxHeartbeats 800000

def dot {R : Type*} [CommRing R] {n : ℕ} (f : ℕ → R) (c : Fin n → R) (t : ℕ) :=
  ∑ j, f (t + j.val) * c j

theorem w_pair (n : ℕ) : w (2*n) + w (2*n+1) = if w n = 1 then 3 else 5 := by
  rw [w_even, w_odd]
  obtain ⟨hl, hu⟩ := w_range n
  interval_cases h : w n <;> decide

-- The folded-sum notation and calculation lemmas below are from Wave 1.
abbrev K := ZMod 2
def U (j : ℕ) : K := w j
def V (j : ℕ) : K := U (2*j)

lemma comp (i : ℕ) : U (2*i+1) = V i + 1 := by
  have h : U (2*i) + U (2*i+1) = 1 := by
    unfold U
    rw [← Nat.cast_add,w_pair]
    split <;> decide
  unfold V
  exact (show ∀ x y : K, x+y = 1 → y = x+1 by decide) _ _ h

lemma halve (i : ℕ) : V (2*i) = V i := by
  unfold V U
  rw [w_even (2*i),w_even i]
  obtain ⟨hl,hu⟩ := w_range i
  interval_cases h : w i <;> decide

/-- In a symmetric double sum over F₂, the off-diagonal terms cancel. -/
lemma diag {I : Type} [Fintype I] (f : I → I → K) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = ∑ i, f i i := by
  classical
  let g : I × I → K := fun p => if p.1 = p.2 then 0 else f p.1 p.2
  have hz : ∑ p ∈ (univ : Finset I) ×ˢ univ, g p = 0 := by
    apply Finset.sum_involution (fun p _ => p.swap)
    · rintro ⟨i,j⟩ _
      by_cases h : i = j
      · simp [g,h]
      simp [g,h,Ne.symm h,hs i j,CharTwo.add_self_eq_zero]
    · rintro ⟨i,j⟩ _ he
      simp only [Prod.swap_prod_mk,ne_eq,Prod.mk.injEq]
      intro ⟨h,_⟩; exact he (by simp [g,h])
    · simp
    · simp
  rw [sum_product] at hz
  rw [← zero_add (∑ i, f i i), ← hz, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ha : f i i = ∑ j, if i = j then f i j else 0 := by simp
  rw [ha,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold g
  by_cases h : i = j <;> simp [h]

variable {d : ℕ}
def oddPart (c : Fin (d+1) → K) (i : Fin (d+1)) := if i.val%2 = 0 then 0 else c i
def total (c : Fin (d+1) → K) := ∑ i, c i
def foldV (c : Fin (d+1) → K) (t : ℕ) := ∑ i, V (t+i.val/2) * c i

lemma square (c : Fin (d+1) → K) (f : ℕ → K) (a : Fin (d+1) → ℕ) (t : ℕ) :
    (∑ i, (∑ j, f (t + a i + a j) * c j) * c i) =
    ∑ i, f (t+2*a i) * c i := by
  simp only [sum_mul]
  rw [diag (fun i j => f (t + a i + a j) * c j * c i) (by
    intro i j
    rw [show t+a i+a j = t+a j+a i by omega]
    ring)]
  apply sum_congr rfl
  intro i _
  rw [show t+a i+a i = t+2*a i by omega, mul_assoc,
    (show ∀ x : K, x*x = x by decide) (c i)]

lemma fold_square (c : Fin (d+1) → K) (t : ℕ) :
    (∑ i, foldV c (t+i.val/2) * c i) = foldV c (t/2) ∨ t%2 ≠ 0 := by
  by_cases ht : t%2 = 0
  · left
    unfold foldV
    rw [square c V (fun i => i.val/2) t]
    apply sum_congr rfl
    intro i _
    rw [show t+2*(i.val/2) = 2*(t/2+i.val/2) by omega, halve]
  · exact Or.inr ht

lemma dot_even (c : Fin (d+1) → K) (t : ℕ) :
    dot U c (2*t) = foldV c t + total (oddPart c) := by
  unfold dot foldV total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold oddPart
  split
  · rw [show 2*t+i.val = 2*(t+i.val/2) by omega,add_zero]; rfl
  · rw [show 2*t+i.val = 2*(t+i.val/2)+1 by omega,comp,add_mul,one_mul]

lemma dot_pair (c : Fin (d+1) → K) (t : ℕ) :
    dot U c (2*t) + dot U c (2*t+1) =
      total c + foldV (oddPart c) t + foldV (oddPart c) (t+1) := by
  unfold dot foldV total
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold oddPart
  by_cases h : i.val%2 = 0
  · rw [if_pos h, show 2*t+1+i.val = 2*(t+i.val/2)+1 by omega,
      show 2*t+i.val = 2*(t+i.val/2) by omega,comp]
    change V _ * _ + _ = _
    simp [add_mul,← add_assoc,CharTwo.add_self_eq_zero]
  · rw [if_neg h, show 2*t+1+i.val = 2*(t+1+i.val/2) by omega,
      show 2*t+i.val = 2*(t+i.val/2)+1 by omega,comp]
    change _ + V _ * _ = _
    ring

-- New obstruction at the other end of the gap spectrum.
theorem miss_even {m : ℕ} (hm : 0 < m) (c : Fin (2*m+1) → K)
    (hl : c (Fin.last (2*m)) = 1) (hz : ∀ t < 2*m, dot U c t = 0) :
    dot U c (2*m) = 0 := by
  by_contra hn
  let b := oddPart c
  have ev (t : ℕ) (ht : t < m) : foldV c t = total b := by
    have h := dot_even c t
    rw [hz _ (by omega)] at h
    exact (show ∀ x y : K, 0 = x+y → x=y by decide) _ _ h
  have hh : foldV c m = total b + 1 := by
    have h := dot_even c m
    exact (show ∀ x y z : K, z ≠ 0 → z=x+y → x=y+1 by decide) _ _ _ hn h
  have e : ∀ i : Fin (2*m+1),
      foldV c (0+i.val/2) * c i =
      total b * c i + if i = Fin.last (2*m) then 1 else 0 := by
    intro i
    by_cases hi : i = Fin.last (2*m)
    · subst i; rw [hl,Fin.val_last,show 0+2*m/2=m by omega,hh]; simp
    have ne : i.val ≠ 2*m := fun h => hi (Fin.ext h)
    rw [ev _ (by omega),if_neg hi,add_zero]
  have eq := (fold_square c 0).resolve_right (by decide)
  simp only [e,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true] at eq
  change total b * total c + 1 = foldV c 0 at eq
  rw [ev 0 hm] at eq
  obtain ⟨hb,ha⟩ := (show ∀ x y : K, x*y+1=x → x=1 ∧ y=0 by decide) _ _ eq
  have constB (j : ℕ) (hj : j ≤ m) : foldV b j = foldV b 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := dot_pair c j
      rw [hz _ (by omega),hz _ (by omega),ha,zero_add,zero_add] at h
      exact ((show ∀ x y : K, 0=x+y → y=x by decide) _ _ h).trans (ih (by omega))
  have zero : (∑ i, foldV b (i.val/2) * c i) = 0 := by
    simp_rw [show ∀ i : Fin (2*m+1), foldV b (i.val/2) = foldV b 0 from
      fun i => constB _ (by omega)]
    rw [← mul_sum,show ∑ i, c i = 0 from ha,mul_zero]
  have swap : (∑ i, foldV b (i.val/2) * c i) = ∑ i, foldV c (i.val/2) * b i := by
    simp only [foldV, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [Nat.add_comm (j.val/2)]; ring
  rw [swap] at zero
  have val (i : Fin (2*m+1)) : foldV c (i.val/2) * b i = b i := by
    by_cases h : i.val/2 < m
    · rw [ev _ h,hb,one_mul]
    · simp [b,oddPart,show i.val%2 = 0 by omega]
  simp_rw [val] at zero
  exact one_ne_zero (hb.symm.trans zero)

def h (n : ℕ) : ℤ := (H (fun i => (w i : ℤ)) n).det

theorem h_mod_two (n : ℕ) : (h n : K) = (H U n).det := by
  change Int.castRingHom K (H (fun i => (w i : ℤ)) n).det = _
  rw [RingHom.map_det]
  congr 1

theorem pairs (m : ℕ) (hm : 0 < m) :
    2 ∣ h (2*m) ∨ 2 ∣ h (2*m+1) := by
  suffices (H U (2*m)).det = 0 ∨ (H U (2*m+1)).det = 0 by
    rw [← h_mod_two, ← h_mod_two, ZMod.intCast_zmod_eq_zero_iff_dvd,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    simpa using this
  by_cases hd : (H U (2*m)).det = 0
  · exact Or.inl hd
  right
  obtain ⟨a,ha⟩ := Contract.solvable U (2*m) (isUnit_iff_ne_zero.mpr hd)
    (fun t => -U (2*m+t))
  let c : Fin (2*m+1) → K := fun i => if i.val = 2*m then 1 else a i.val
  have hl : c (Fin.last (2*m)) = 1 := by simp [c]
  have hz (t : ℕ) (ht : t < 2*m) : dot U c t = 0 := by
    unfold dot
    rw [Fin.sum_univ_castSucc,hl,Fin.val_last,mul_one,Nat.add_comm t (2*m)]
    have ee : (∑ i : Fin (2*m), U (t+i.castSucc.val) * c i.castSucc) =
        Contract.tap U (2*m) a t := by
      unfold Contract.tap
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i _
      simp only [c,Fin.val_castSucc, if_neg (show i.val ≠ 2*m by omega)]
      rw [mul_comm,Nat.add_comm]
    rw [ee,ha _ ht,neg_add_cancel]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c,fun hc => one_ne_zero (hl.symm.trans (congrFun hc _)),?_⟩
  funext i
  change dot U c i.val = 0
  by_cases hi : i.val = 2*m
  · rw [hi]; exact miss_even hm c hl hz
  · exact hz _ (by omega)

#print axioms pairs
end Parity

namespace Recoding
open Polynomial Matrix
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Subtract the first letter value. The three new differences under
    substitution are a + x(b-a), x(c-a), b. The rows use two, one and
    zero substitutions, ending at the same dyadic scale. -/
def cyclic (a b c x : R) : Matrix (Fin 3) (Fin 3) R :=
  let u := a + x*(b-a)
  let v := x*(c-a)
  !![u + x^2*(v-u), x^2*(b-u), v;
     a + x^2*(b-a), x^2*(c-a), b;
     a, b, c]

omit [IsDomain R] in
lemma formula (a b c : R) :
    (cyclic (C a) (C b) (C c) X).det =
      C (-a*b^2) +
      C (-b*(a^2-a*b-a*c+b^2))*X^1 +
      C (-a*(a*b-2*b^2+b*c-c^2))*X^2 +
      C (-a^3+2*a^2*b+2*a^2*c-2*a*b^2-a*b*c-2*a*c^2+b^3+b*c^2)*X^3 +
      C (c*(2*a*b-a*c-b^2))*X^4 +
      C (c*(a^2-a*b-a*c+b^2-b*c+c^2))*X^5 := by
  simp [cyclic, Matrix.det_fin_three, two_mul]
  ring

theorem full (a b c : R) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (cyclic (C a) (C b) (C c) X).det ≠ 0 := by
  rw [formula]
  intro e
  have k i := congrArg (fun p : R[X] => p.coeff i) e
  have h0 := k 0
  have h1 := k 1
  have h2 := k 2
  have h3 := k 3
  have h5 := k 5
  norm_num only [coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_zero,if_pos,if_neg,
    add_zero,zero_add] at h0 h1 h2 h3 h5
  have hb : b = 0 := by
    by_contra hb
    have ha : a = 0 := by simpa [hb] using h0
    simp [ha,hb] at h1
  have hc : c = 0 := by
    by_contra hc
    have ha : a = 0 := by simpa [hb,hc] using h2
    simp [ha,hb,hc] at h5
  have ha : a = 0 := by simpa [hb,hc] using h3
  simp [ha,hb,hc] at h
#print axioms full
end Recoding

namespace CF
variable {K : Type*} [CommRing K] [CharP K 2]
set_option maxHeartbeats 800000

def L (v : K) := v+1
def Q (v : K) := v^2+v+1
def A (v z : K) := (v^3+v^2+z^4, v^2*(v^2+z^4))
def B (v z : K) := (v^2+Q v*z^4, v^3+v^2+z^4)
def Y (v z : K) := (v+1+v^2*z^4, v^3)
def Z (v H r : K) := (1+v^2*H*r^4, H+v^2+v^2*r^4)

/-- For the quotient P of D/N, replace N/D by (D+PN)/N. -/
def emit (P : K) (u : K × K) := (u.2+P*u.1,u.1)

theorem start (v z : K) : emit (L v) (A v z) = B v z := by
  unfold A B Q L emit
  apply Prod.ext <;> simp only
  grind

theorem initial_loop (v z t : K) (h : z*t=v*(z+1)) :
    let u := emit (v^2) (B v z)
    v^2*u.1=z^4*(B v t).1 ∧ v^2*u.2=z^4*(B v t).2 := by
  have hh : z^4*t^4=v^4*(z^4+1) := by rw [← mul_pow,h,mul_pow]; grind
  simp only [emit,B,Q]
  constructor <;> grind

theorem initial_exit (v z : K) :
    emit (L v) (B v z) = (v^3*z^4, v^2+Q v*z^4) := by
  simp only [emit,L,Q,B]
  apply Prod.ext <;> simp only
  grind

theorem choose (v r : K) :
    emit (L v) (Y v (1+r)) = Z v (L v) r ∧
    emit (Q v) (Y v r) = Z v (Q v) r := by
  simp only [emit,L,Q,Y,Z]
  constructor <;> apply Prod.ext <;> simp only <;> try grind

theorem loop (v H r t : K) (h : v*r*(t+1)=1) :
    let u := emit (v^2) (Z v H r)
    u.1=v^2*r^4*(Z v H t).1 ∧ u.2=v^2*r^4*(Z v H t).2 := by
  have hh : v^4*r^4*t^4+v^4*r^4=1 := by
    have e := congrArg (fun x => x^4) h
    simp only [mul_pow,one_pow] at e
    grind
  simp only [emit,Z]
  constructor <;> grind

theorem finish (v H r : K) (h : H=L v ∨ H=Q v) :
    emit (H+v^2) (Z v H r) = (v^5*r^4,1+v^2*H*r^4) := by
  rcases h with rfl | rfl <;> simp only [Z,emit,L,Q] <;>
    apply Prod.ext <;> simp only <;> try grind

/-- The last output of a block is P^4/v for P divisible by v.
    Cross multiplication avoids any nonzero-divisor assumptions. -/
theorem initial_long (v z P t : K) (h : z*(P+t)=1) :
    let N := v^3*z^4
    let D := v^2+Q v*z^4
    v^2*(v*D+P^4*N) = N*(Y v (1+t)).1 := by
  have e : z^4*P^4+z^4*t^4=1 := by
    have g := congrArg (fun x => x^4) h
    simp only [mul_pow,one_pow] at g
    grind
  simp only [Q,Y]; grind

theorem long (v r P t : K) (h : v*r*(P+t)=1) :
    let N := v^5*r^4
    v^2*(v*(1+v^2*L v*r^4)+P^4*N) = N*(Y v t).1 ∧
    v^2*(v*(1+v^2*Q v*r^4)+P^4*N) = N*(Y v (1+t)).1 := by
  have e : v^4*r^4*P^4+v^4*r^4*t^4=1 := by
    have g := congrArg (fun x => x^4) h
    simp only [mul_pow,one_pow] at g
    grind
  simp only [L,Q,Y]
  constructor <;> grind

#print axioms start
#print axioms initial_loop
#print axioms initial_exit
#print axioms choose
#print axioms loop
#print axioms finish
#print axioms initial_long
#print axioms long
end CF

namespace Mahler
open PowerSeries
set_option maxHeartbeats 1000000
variable {R : Type*} [CommRing R]
local notation "D" => expand 2 (by decide)

/-- Coefficient section with residue i modulo two. -/
def sectionAt (i : ℕ) (f : PowerSeries R) :=
  PowerSeries.mk (fun k => coeff (2*k+i) f)

lemma interleave (f : PowerSeries R) :
    f = D (sectionAt 0 f) + X * D (sectionAt 1 f) := by
  apply PowerSeries.ext
  intro n
  rw [map_add]
  cases n with
  | zero => simp [sectionAt,coeff_expand,constantCoeff_mk]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_expand, coeff_expand]
    by_cases he : 2 ∣ n
    · simp only [he, if_true, if_neg (show ¬2 ∣ n+1 by omega),zero_add,sectionAt,coeff_mk]
      rw [show 2*(n/2)+1 = n+1 by omega]
    · rw [if_neg he,if_pos (by omega),add_zero]
      simp only [sectionAt, coeff_mk, show 2*((n+1)/2) = n+1 by omega,Nat.add_zero]

def short (d : ℕ) (p : PowerSeries R) := ∀ n > d, coeff n p = 0

lemma linear_form (p : PowerSeries R) (hp : short 1 p) :
    p = C (coeff 0 p) + X * C (coeff 1 p) := by
  apply PowerSeries.ext
  intro n
  rw [map_add]
  match n with
  | 0 => simp
  | 1 => rw [coeff_succ_X_mul]; simp
  | n+2 => rw [coeff_succ_X_mul,hp _ (by omega)]; simp

def rel (p q r s : PowerSeries R) :=
  p * I R 1 + q * I R 2 + r * I R 3 + s * I R 4

lemma base_rel (p q r s : PowerSeries R)
    (a : short 1 p) (b : short 1 q) (c : short 1 r) (d : short 1 s)
    (h : ∀ j < 9, coeff j (rel p q r s) = 0) : p=0 ∧ q=0 ∧ r=0 ∧ s=0 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have hx (f : PowerSeries R) (n : ℕ) : coeff n (X*f) =
      if n = 0 then 0 else coeff (n-1) f := by
    cases n <;> simp [coeff_succ_X_mul]
  unfold rel at h0 h1 h2 h3 h4 h6 h7 h8
  rw [linear_form p a,linear_form q b,linear_form r c,linear_form s d] at h0 h1 h2 h3 h4 h6 h7 h8
  have w0 : w 0 = 1 := by rw [w]
  have w1 : w 1 = 2 := by rw [w]; simp [w0,sndL]
  have w2 : w 2 = 2 := by change w (2*1) = _; rw [w_even,w1]; rfl
  have w3 : w 3 = 3 := by change w (2*1+1) = _; rw [w_odd,w1]; rfl
  have w4 : w 4 = 2 := by change w (2*2) = _; rw [w_even,w2]; rfl
  have w5 : w 5 = 3 := by change w (2*2+1) = _; rw [w_odd,w2]; rfl
  have w6 : w 6 = 1 := by change w (2*3) = _; rw [w_even,w3]; rfl
  have w7 : w 7 = 4 := by change w (2*3+1) = _; rw [w_odd,w3]; rfl
  have w8 : w 8 = 2 := by change w (2*4) = _; rw [w_even,w4]; rfl
  norm_num only [map_add,add_mul,mul_assoc,hx,coeff_C_mul,I,series,coeff_mk,
    w0,w1,w2,w3,w4,w5,w6,w7,w8,if_true, if_false, mul_one,mul_zero,zero_add,add_zero,
    Nat.reduceSub] at h0 h1 h2 h3 h4 h6 h7 h8
  rw [linear_form p a,linear_form q b,linear_form r c,linear_form s d]
  simp_all

lemma halve_short {p q : PowerSeries R} {m : ℕ} (hp : short (2*m) p)
    (hq : short (2*m) q) (i : ℕ) : short m (sectionAt i (p+X*q)) := by
  intro n hn
  rw [sectionAt, coeff_mk,map_add, hp _ (by omega)]
  obtain ⟨j,he⟩ : ∃ j, 2*n+i=j+1 := ⟨2*n+i-1,by omega⟩
  rw [he,coeff_succ_X_mul,hq _ (by omega),add_zero]

lemma split_rel (p q r s : PowerSeries R) :
    let f := fun i => rel (sectionAt i (p+X*q)) (sectionAt i (q+X*r))
      (sectionAt i (p+X*s)) (sectionAt i (r+X*q))
    rel p q r s = D (f 0) + X * D (f 1) := by
  intro f
  obtain ⟨a,b,c,d⟩ := indicators R
  calc
    _ = (p+X*q) * D (I R 1) + (q+X*r) * D (I R 2) +
      (p+X*s) * D (I R 3) + (r+X*q) * D (I R 4) := by
      unfold rel
      conv_lhs =>
        arg 1
        arg 1
        arg 1
        rw [a]
      conv_lhs =>
        arg 1
        arg 1
        arg 2
        rw [b]
      conv_lhs =>
        arg 1
        arg 2
        rw [c]
      conv_lhs =>
        arg 2
        rw [d]
      simp only [map_add]
      ring
    _ = _ := by
      conv_lhs =>
        rw [interleave (p+X*q),interleave (q+X*r),interleave (p+X*s),interleave (r+X*q)]
      simp only [f,rel,map_add,map_mul]
      ring

theorem independent (k : ℕ) (p q r s : PowerSeries R)
    (a : short (2^k) p) (b : short (2^k) q)
    (c : short (2^k) r) (d : short (2^k) s)
    (h : ∀ j < 9*2^k, coeff j (rel p q r s) = 0) :
    p=0 ∧ q=0 ∧ r=0 ∧ s=0 := by
  induction k generalizing p q r s with
  | zero => exact base_rel p q r s a b c d (by simpa using h)
  | succ k ih =>
    rw [pow_succ'] at a b c d h
    have h' (i : ℕ) (hi : i ≤ 1) := ih _ _ _ _ (halve_short a b i) (halve_short b c i)
      (halve_short a d i) (halve_short c b i) (by
        intro j hj
        have e := h (2*j+i) (by omega)
        rw [split_rel,map_add] at e
        interval_cases i
        · rw [Nat.add_zero,coeff_expand_mul] at e
          have hz (g : PowerSeries R) : coeff (2*j) (X * D g) = 0 := by
            cases j with
            | zero => simp
            | succ j =>
              rw [show 2*(j+1) = 2*j+1+1 by omega,coeff_succ_X_mul,
                  coeff_expand_of_not_dvd _ _ _ (by omega)]
          rw [hz,add_zero] at e
          exact e
        · rw [coeff_expand_of_not_dvd _ _ _ (by omega),coeff_succ_X_mul,
              coeff_expand_mul,zero_add] at e
          exact e)
    obtain ⟨a0,b0,c0,d0⟩ := h' 0 (by decide)
    obtain ⟨a1,b1,c1,d1⟩ := h' 1 (by decide)
    have hp := interleave (p+X*q)
    have hq := interleave (q+X*r)
    have hs := interleave (p+X*s)
    have hr := interleave (r+X*q)
    simp only [a0,b0,c0,d0,a1,b1,c1,d1,map_zero,mul_zero,add_zero] at hp hq hs hr
    have e : (1-X^2)*q = 0 := by linear_combination hq - X*hr
    have hu : IsUnit (1-X^2 : PowerSeries R) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    have eq := hu.mul_left_cancel (e.trans (mul_zero _).symm)
    rw [eq,mul_zero,add_zero] at hp hr
    rw [hp,zero_add] at hs
    exact ⟨hp,eq,hr,X_mul_injective (hs.trans (mul_zero _).symm)⟩

#print axioms independent
end Mahler

namespace Parity
open Mahler PowerSeries
def g : PowerSeries K := PowerSeries.mk V
def b : PowerSeries K := PowerSeries.mk fun n =>
  if w n = 3 then (0:K) else 1

lemma inter (u v z : ℕ → K) (e : ∀ n, u (2*n) = v n)
    (o : ∀ n, u (2*n+1) = v n + z n) :
    PowerSeries.mk u = (1+X) * (PowerSeries.mk v)^2 + X * (PowerSeries.mk z)^2 := by
  have h0 : sectionAt 0 (PowerSeries.mk u) = PowerSeries.mk v := by
    ext n
    simp [sectionAt,e]
  have h1 : sectionAt 1 (PowerSeries.mk u) = PowerSeries.mk v + PowerSeries.mk z := by
    ext n
    simp [sectionAt,o]
  conv_lhs => rw [interleave (PowerSeries.mk u),h0,h1,map_add]
  rw [Mahler.square,Mahler.square]; ring

theorem seed :
    F K = (1+X)*g^2 + X*(J K)^2 ∧
    g = (1+X)*g^2 + X*b^2 := by
  refine ⟨inter U V (fun _ => 1) (fun _ => rfl) comp, inter V V _ halve ?_⟩
  intro n
  unfold V U
  rw [w_even,w_odd,w_even]
  obtain ⟨hl,hu⟩ := w_range n
  interval_cases h : w n <;> decide
#print axioms seed
end Parity

namespace CF
variable {K : Type*} [Field K] [CharP K 2]

theorem seed (v g b z G : K) (hv : v ≠ 0) (hg : g ≠ 0) (hz : b=g*z)
    (h : g=v*g^2+b^2) (hG : v^2*G=1+v^3*g^2) :
    (A v z).2 ≠ 0 ∧ G*(A v z).2 = (A v z).1 := by
  have e : g*(v+z^2) = 1 := by
    apply mul_left_cancel₀ hg
    rw [hz] at h
    linear_combination -h
  have f : g^2*(v^2+z^4)=1 := by
    rw [show v^2+z^4=(v+z^2)^2 by grind, ← mul_pow,e,one_pow]
  change v^2*(v^2+z^4) ≠ 0 ∧ G*(v^2*(v^2+z^4)) = v^3+v^2+z^4
  constructor
  · exact mul_ne_zero (pow_ne_zero _ hv) (right_ne_zero_of_mul (f.symm ▸ one_ne_zero))
  · linear_combination (v^2+z^4)*hG + v^3*f
#print axioms seed
end CF

namespace Perfect
open Mahler Contract PowerSeries Finset
set_option maxHeartbeats 900000
abbrev S := PowerSeries K
local notation "D" => expand 2 (by decide)
local instance : CharP S 2 where
  cast_eq_zero_iff n := by
    have h : (n:S) = 0 ↔ (n:K) = 0 := by
      rw [← PowerSeries.C_injective.eq_iff (a := (n:K)) (b := 0)]
      simp only [map_natCast,map_zero]
    exact h.trans (CharP.cast_eq_zero_iff K 2 n)

def Regular (s : S) := ∀ n, (H (fun j => coeff j s) n).det ≠ 0

lemma jacobi (s : S) (hs : Regular s) :
    ∃ (a : K) (r : S), Regular r ∧ (1+X*C a+X^2*r)*s=1 := by
  let u := fun j => coeff j s
  have h0 : u 0 = 1 := by
    have e := hs 1
    rw [Matrix.det_fin_one] at e
    exact (show ∀ x : K, x ≠ 0 → x=1 by decide) _ e
  let a : ℕ → K := fun _ => u 1
  let c : ℕ → K := fun _ => 1
  have ha : ∀ t < 1, u (1+t) + tap u 1 a t = 0 := by
    intro t ht
    rw [show t=0 by omega]
    simp [tap,a,h0,CharTwo.add_self_eq_zero]
  have hc : ∀ t < 1, tap u 1 c t = if t+1=1 then 1 else 0 := by
    intro t ht; rw [show t=0 by omega]; simp [tap,c,h0]
  let r := PowerSeries.mk (tail u 1 a c)
  refine ⟨u 1, r, fun n => ?_, ?_⟩
  · have e := hs (1+n)
    change (H u (1+n)).det ≠ 0 at e
    rw [contract _ _ _ _ ha hc] at e
    simpa only [r,coeff_mk] using right_ne_zero_of_mul e
  · have h (i : ℕ) : coeff i (r*s) = u (i+2) + u 1 * u (i+1) := by
      have e := convolution u 1 a c i 0
      rw [row] at e
      simp only [tap,sum_range_one,c,a,one_mul,Nat.zero_add,Nat.add_zero] at e
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l => coeff k r * coeff l s), sum_range_succ]
      simp only [r,coeff_mk,Nat.sub_self, show coeff 0 s = 1 from h0,mul_one]
      rw [show i+2=1+(1+i) by omega,show i+1=1+i by omega,e, add_comm]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [show 1+(i-1-k)=i-k by omega]
    rw [add_mul,add_mul,one_mul,mul_assoc,mul_assoc]
    ext n
    match n with
    | 0 =>
      have h0' : constantCoeff s = 1 := by rw [← coeff_zero_eq_constantCoeff]; exact h0
      simp [h0']
    | 1 =>
      rw [map_add,map_add,coeff_succ_X_mul,coeff_C_mul,coeff_X_pow_mul',
        if_neg (by decide),coeff_one,if_neg (by decide)]
      change u 1 + u 1 * u 0 + 0 = 0
      rw [h0,mul_one,CharTwo.add_self_eq_zero,add_zero]
    | i+2 =>
      rw [map_add,map_add,coeff_succ_X_mul,coeff_C_mul,coeff_X_pow_mul,h,coeff_one,
        if_neg (by omega)]
      exact CharTwo.add_self_eq_zero _

local notation "E" => sectionAt 0
lemma evenSplit (p q : S) : E (D p + X*D q) = p := by
  ext n
  rw [sectionAt,coeff_mk,Nat.add_zero,map_add,coeff_expand_mul]
  cases n with
  | zero => simp
  | succ j =>
    rw [show 2*(j+1) = 2*j+1+1 by omega,coeff_succ_X_mul,
      coeff_expand_of_not_dvd _ _ _ (by omega),add_zero]

def err (s : S) := E ((1+X)*s) + 1 + X*s

lemma transport (s r : S) (a : K) (h : (1+X*C a+X^2*r)*s=1) :
    err s = X*s*err r := by
  let p := E ((1+X)*r)
  let q := sectionAt 1 ((1+X)*r)
  have f : D p + X*D q = (1+X)*r := (interleave _).symm
  have e : (1+X)*s = D ((1+X*C a+X*p)*s) + X*D ((1+C a+X*q)*s) := by
    rw [map_mul,map_mul,map_add,map_add,map_mul,map_mul,map_one,expand_X,expand_C,
      map_add,map_add,map_mul,map_one,expand_C,expand_X,Mahler.square s]
    calc
      _ = (1+X)*(1+X*C a+X^2*r)*s^2 := by
        rw [mul_assoc (1+X),pow_two s, ← mul_assoc _ s s,h,one_mul]
      _ = _ := by linear_combination -X^2*s^2*f
  unfold err
  rw [e,evenSplit]
  change (1+X*C a+X*p)*s + 1 + X*s = X*s*(p+1+X*r)
  have h2 : (2:S)=0 := by simpa using CharP.cast_eq_zero S 2
  linear_combination h + (1-X^2*s*r)*h2

lemma vanish (k : ℕ) (s : S) (h : Regular s) : X^k ∣ err s := by
  induction k generalizing s with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    obtain ⟨a,r,hr,he⟩ := jacobi s h
    obtain ⟨t,ht⟩ := ih r hr
    rw [transport _ _ _ he,ht]
    exact ⟨s*t,by ring⟩

theorem necessary (s : S) (h : Regular s) :
    ∃ z : S, (1+X)*s = 1+(X*s)^2 + X*z^2 := by
  have h0 : err s = 0 := by
    ext i
    rw [map_zero]
    exact X_pow_dvd_iff.mp (vanish (i+1) s h) _ (by omega)
  have eq : E ((1+X)*s) = 1+X*s := by
    unfold err at h0
    rw [add_assoc] at h0
    exact (eq_neg_of_add_eq_zero_left h0).trans (CharTwo.neg_eq _)
  refine ⟨sectionAt 1 ((1+X)*s),?_⟩
  conv_lhs => rw [interleave ((1+X)*s),eq,map_add,map_one,Mahler.square,Mahler.square]

/-- The homogeneous equation for perfect complexity has no nonzero
    solution at the power series place T=0 over the binary field. -/
theorem obstruction (p q z : S) (hq : q ≠ 0) :
    (1+X)*p*q ≠ q^2+p^2+X*z^2 := by
  intro h
  have descend (k : ℕ) (p q z : S) (e : (1+X)*p*q = q^2+p^2+X*z^2) :
      X^k ∣ q := by
    induction k generalizing p q z with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      have e0 := congrArg (constantCoeff (R:=K)) e
      simp only [map_mul,map_one,map_pow,map_add,constantCoeff_X,zero_mul,one_mul,add_zero] at e0
      obtain ⟨hp,hq⟩ := (show ∀ a b : K, a*b=b^2+a^2 → a=0 ∧ b=0 by decide) _ _ e0
      obtain ⟨u,rfl⟩ := X_dvd_iff.mpr hp
      obtain ⟨v,rfl⟩ := X_dvd_iff.mpr hq
      have eq : X*((1+X)*u*v) = X*(v^2+u^2)+z^2 := by
        apply X_mul_injective
        dsimp only
        linear_combination e
      have hz := congrArg (constantCoeff (R:=K)) eq
      simp at hz
      obtain ⟨w,rfl⟩ := X_dvd_iff.mpr (show constantCoeff z = 0 by simpa [eq_comm] using hz)
      have hh : (1+X)*u*v = v^2+u^2+X*w^2 := by
        apply X_mul_injective
        dsimp only
        linear_combination eq
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih u v w hh)
  apply hq
  ext i
  rw [map_zero]
  exact X_pow_dvd_iff.mp (descend (i+1) p q z h) _ (by omega)

#print axioms jacobi
#print axioms necessary
#print axioms obstruction

open Mahler PowerSeries

/-- A root at T=0 of the minimal polynomial of the Laurent series
    G=T⁻¹ F(T⁻¹). In this namespace PowerSeries.X plays the role of T. -/
def iterateAtZero (g : S) : S :=
  (J K)^2 + (1+X)*(g^2+g^4+X^4*g^8)

lemma estimate (n : ℕ) (s t : S) (h : X^(n+1) ∣ s-t) :
    X^(n+2) ∣ iterateAtZero s - iterateAtZero t := by
  have hh : X^(n+2) ∣ s^2-t^2 := by
    have e : s^2-t^2 = (s-t)^2 := by
      rw [sub_eq_add_neg, CharTwo.neg_eq, sub_eq_add_neg, CharTwo.neg_eq]
      exact (add_pow_char _ _ 2).symm
    rw [e]
    exact dvd_trans (pow_dvd_pow X (show n+2 ≤ (n+1)*2 by omega))
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h 2)
  have h4 : X^(n+2) ∣ s^4-t^4 :=
    dvd_trans hh ⟨s^2+t^2,by ring⟩
  have h8 : X^(n+2) ∣ s^8-t^8 :=
    dvd_trans h4 ⟨s^4+t^4,by ring⟩
  unfold iterateAtZero
  rw [add_sub_add_left_eq_sub, ← mul_sub, add_sub_add_comm, add_sub_add_comm, ← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_add hh h4) (dvd_mul_of_dvd_right h8 _)) _

def approx : ℕ → S
  | 0 => 1
  | n+1 => iterateAtZero (approx n)

lemma progress (n : ℕ) : X^(n+1) ∣ approx (n+1) - approx n := by
  induction n with
  | zero =>
    rw [zero_add,pow_one,X_dvd_iff,approx,approx]
    simp [approx,iterateAtZero,J,series,CharTwo.add_self_eq_zero]
  | succ k ih => exact estimate k _ _ ih

def root : S := PowerSeries.mk fun i => coeff i (approx i)

lemma close (k : ℕ) : X^(k+1) ∣ root - approx k := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub,sub_eq_zero,root,coeff_mk]
  induction k with
  | zero => rw [show m=0 by omega]
  | succ k ih =>
    by_cases e : m=k+1
    · rw [e]
    have f := X_pow_dvd_iff.mp (progress k) m (by omega)
    rw [map_sub,sub_eq_zero] at f
    rw [f,ih (by omega)]

theorem place :
    constantCoeff root = 1 ∧
    (1+X)^2*root=1+(1+X)^3*(root^2+root^4+X^4*root^8) := by
  have fix : root = iterateAtZero root := by
    ext n
    have h := X_pow_dvd_iff.mp (estimate n root _ (close n)) n (by omega)
    rw [map_sub,sub_eq_zero] at h
    have e := X_pow_dvd_iff.mp (close (n+1)) n (by omega)
    rw [map_sub,sub_eq_zero] at e
    exact e.trans h.symm
  constructor
  · simp [root,approx]
  · have j := geo K
    rw [sub_eq_add_neg,CharTwo.neg_eq] at j
    conv_lhs => rw [fix,iterateAtZero]
    rw [mul_add,← mul_pow,j,one_pow]
    ring
#print axioms place
end Perfect
