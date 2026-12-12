import Mathlib

/-! Hankel matrices of the fixed point of 12 / 23 / 14 / 32.
    The infinite-scale argument and the finite certificate share the same
    definition of the word and the same singularity criterion. -/
namespace Shallit
open Matrix Finset
set_option maxHeartbeats 800000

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

theorem w_pair (n : ℕ) : w (2*n) + w (2*n+1) = if w n = 1 then 3 else 5 := by
  rw [w_even, w_odd]
  obtain ⟨hl, hu⟩ := w_range n
  interval_cases h : w n <;> decide

section Hankel
variable {R : Type*} [CommRing R] [IsDomain R]

def H (u : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => u (i.val + j.val)

def h (n : ℕ) : ℤ := (H (fun i => (w i : ℤ)) n).det

def dot {n : ℕ} (f : ℕ → R) (c : Fin n → R) (t : ℕ) :=
  ∑ j, f (t + j.val) * c j

theorem singular {u : ℕ → R} {n : ℕ} :
    (H u n).det = 0 ↔ ∃ c : Fin n → R, c ≠ 0 ∧ ∀ t < n, dot u c t = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  constructor
  · intro e t ht
    exact congrFun e ⟨t, ht⟩
  · intro e
    funext i
    exact e i.val i.isLt

omit [IsDomain R] in
theorem last_nz {n : ℕ} {c : Fin n → R} (hc : c ≠ 0) :
    ∃ k, c k ≠ 0 ∧ ∀ j, k.val < j.val → c j = 0 := by
  classical
  have ex : (univ.filter fun j => c j ≠ 0).Nonempty := by
    by_contra hempty
    apply hc
    funext j
    by_contra hne
    exact hempty ⟨j, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  obtain ⟨k, hk, hm⟩ := exists_max_image _ Fin.val ex
  refine ⟨k, (mem_filter.mp hk).2, fun j hj => ?_⟩
  by_contra hne
  exact (not_le.mpr hj) (hm j (mem_filter.mpr ⟨mem_univ _, hne⟩))

theorem dot_last {n : ℕ} {c : Fin n → R} (k : Fin n)
    (hz : ∀ j, k.val < j.val → c j = 0)
    {f : ℕ → R} {t : ℕ} (hf : ∀ i < t + k.val, f i = 0) :
    dot f c t = f (t + k.val) * c k := by
  unfold dot
  apply sum_eq_single k
  · intro j _ hj
    rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun e => hj (Fin.ext e)) with hl|hl
    · rw [hf _ (by omega), zero_mul]
    · rw [hz _ hl, mul_zero]
  · simp

omit [IsDomain R] in
/-- Two finite linear filters commute. -/
theorem dot_swap {m n : ℕ} (u : ℕ → R) (v : Fin m → R) (c : Fin n → R) (t : ℕ) :
    dot (dot u v) c t = dot (dot u c) v t := by
  simp only [dot, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show t + j.val + i.val = t + i.val + j.val by omega]
  ring

/-- A filter of length d+1 with its first nonzero residual at s
    excludes every kernel vector of H(s+1) of degree at least d. -/
theorem shorter {d s : ℕ} {u : ℕ → R} {v : Fin (d+1) → R}
    (hs : dot u v s ≠ 0) (hlo : ∀ j < s, dot u v j = 0)
    {c : Fin (s+1) → R} (hc : ∀ t < s+1, dot u c t = 0)
    (k : Fin (s+1)) (hk : c k ≠ 0) (hz : ∀ j, k.val < j.val → c j = 0) :
    k.val < d := by
  by_contra! hd
  have ez : dot (dot u v) c (s-k.val) = 0 := by
    rw [dot_swap]
    unfold dot
    apply sum_eq_zero
    intro i _
    change dot u c (s-k.val + i.val) * v i = 0
    rw [hc _ (by omega), zero_mul]
  rw [dot_last k hz (by rw [Nat.sub_add_cancel (by omega)]; exact hlo),
    Nat.sub_add_cancel (by omega)] at ez
  exact mul_ne_zero hs hk ez

end Hankel

section Scales
variable {R : Type*} [CommRing R] [IsDomain R]

theorem degree_ge {n d : ℕ} {u : ℕ → R} (hnd : d ≤ n)
    (hd : (H u d).det ≠ 0) {c : Fin n → R} (hc : ∀ t < n, dot u c t = 0)
    (k : Fin n) (hk : c k ≠ 0) (hz : ∀ j, k.val < j.val → c j = 0) :
    d ≤ k.val := by
  by_contra! hlt
  let b : Fin d → R := fun i => c (Fin.castLE hnd i)
  apply hd
  apply singular.mpr
  refine ⟨b, fun e => hk (congrFun e ⟨k.val,hlt⟩), fun t ht => ?_⟩
  rw [← hc t (by omega)]
  let g (i : ℕ) := if hi : i < n then c ⟨i,hi⟩ else 0
  have aux (m : ℕ) (hm : m ≤ n) :
      dot u (fun i : Fin m => c (Fin.castLE hm i)) t =
        ∑ j ∈ range m, u (t+j) * g j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => u (t+j) * g j)]
    apply sum_congr rfl
    intro i _
    simp [g, Fin.castLE, show i.val < n by omega]
  change dot u (fun i : Fin d => c (Fin.castLE hnd i)) t =
    dot u (fun i : Fin n => c (Fin.castLE le_rfl i)) t
  rw [aux d, aux n]
  apply sum_subset (range_mono hnd)
  intro j hj hjd
  simp only [mem_range] at hj hjd
  simp [g, hj, hz ⟨j,hj⟩ (by simp; omega)]

theorem next_normal {d : ℕ} {u : ℕ → R} (hd : (H u d).det ≠ 0)
    {v : Fin (d+1) → R} {s : ℕ} (hds : d ≤ s)
    (hs : dot u v s ≠ 0) (hlo : ∀ t < s, dot u v t = 0) :
    (H u (s+1)).det ≠ 0 := by
  intro e
  obtain ⟨c, hc, he⟩ := singular.mp e
  obtain ⟨k, hk, hz⟩ := last_nz hc
  exact (shorter hs hlo he k hk hz).not_ge (degree_ge (by omega) hd he k hk hz)

/-- Aligned copies of equal letters expand to equal dyadic blocks. -/
theorem block_eq {i j : ℕ} (hij : w i = w j) (r t : ℕ) (ht : t < 2^r) :
    w (i * 2^r + t) = w (j * 2^r + t) := by
  induction r generalizing t with
  | zero => simp only [pow_zero] at ht; simp [show t = 0 by omega, hij]
  | succ r ih =>
    rw [pow_succ] at ht ⊢
    have he := ih (t/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one t with h|h
    · have aux (k : ℕ) : k * (2^r*2) + t = 2*(k * 2^r + t/2) := by
        rw [← mul_assoc]; omega
      rw [aux, aux j, w_even, w_even, he]
    · have aux (k : ℕ) : k * (2^r*2) + t = 2*(k * 2^r + t/2)+1 := by
        rw [← mul_assoc]; omega
      rw [aux, aux j, w_odd, w_odd, he]

theorem split_block (r : ℕ) : w (2*2^r) = 2 ∧ w (3*2^r) = 1 ∨
    (r = 0 ∧ w (2*2^r) = 2 ∧ w (3*2^r) = 3) := by
  induction r with
  | zero =>
    right
    norm_num [w, fstL, sndL]
  | succ r ih =>
    left
    rw [pow_succ, ← mul_assoc, ← mul_assoc, mul_comm _ 2, mul_comm (3*2^r) 2,
      w_even (2*2^r), w_even (3*2^r)]
    rcases ih with ⟨h1,h2⟩ | ⟨_,h1,h2⟩ <;> rw [h1,h2] <;> decide

/-- A degree d filter with d ≤ 2^r must detect the break just
    after the doubled block, over any integral domain. -/
theorem detect (r d l : ℕ) (hl : l ≤ 2^r) (hd : d ≤ 2^r) (c : Fin (d+1) → R)
    (hc : c (Fin.last d) ≠ 0) :
    ∃ t ≤ 3*2^r - d - l, dot (fun i => (w (l+i) : R)) c t ≠ 0 := by
  classical
  by_contra! hzero
  let f (i : ℕ) : R := (w (l+i) : R)
  let a := 2*2^r - d - l
  let b := 3*2^r - d - l
  have hdiff : dot f c a - dot f c b ≠ 0 := by
    unfold dot
    rw [← sum_sub_distrib]
    rw [sum_eq_single (Fin.last d)]
    · unfold f
      simp only [Fin.val_last, show l+(a+d) = 2*2^r by unfold a; omega,
        show l+(b+d) = 3*2^r by unfold b; omega, ← sub_mul]
      refine mul_ne_zero ?_ hc
      rcases split_block r with ⟨he,ho⟩ | ⟨_,he,ho⟩ <;>
        rw [he,ho] <;> norm_num
    · intro j _ hj
      have hjd : j.val < d := by
        have : j.val ≠ d := fun he => hj (Fin.ext he)
        omega
      have hw := block_eq (i:=1) (j:=2) (by norm_num [w, fstL, sndL]) r
        (2^r - d + j.val) (by omega)
      rw [show 1*2^r + (2^r-d+j.val) = l + (a + j.val) by unfold a; omega,
        show 2*2^r + (2^r-d+j.val) = l + (b + j.val) by unfold b; omega] at hw
      simp [f,hw]
    · simp
  exact hdiff (sub_eq_zero.mpr ((hzero a (by unfold a; omega)).trans
    (hzero b le_rfl).symm))

/-- A bound for a gap starting at a nonsingular order d. -/
theorem gap (R : Type*) [CommRing R] [IsDomain R] (r d l : ℕ) (hl : l ≤ 2^r) (hle : d ≤ 2^r)
    (hd : (H (fun i => (w (l+i) : R)) d).det ≠ 0) :
    ∃ m, d < m ∧ m + d + l ≤ 3*2^r + 1 ∧ (H (fun i => (w (l+i) : R)) m).det ≠ 0 := by
  classical
  let u := fun i => (w (l+i) : R)
  by_cases hn : (H u (d+1)).det = 0
  · obtain ⟨v,hv,he⟩ := singular.mp hn
    obtain ⟨k,hk,hz⟩ := last_nz hv
    have hkd := degree_ge (by omega) hd he k hk hz
    rw [show k = Fin.last d by apply Fin.ext; simp; omega] at hk
    obtain ⟨t,ht,ht'⟩ := detect r d l hl hle v hk
    have ex : ∃ s, dot u v s ≠ 0 := ⟨t,ht'⟩
    have hlo : ∀ j < Nat.find ex, dot u v j = 0 := fun j hj =>
      not_not.mp (Nat.find_min ex hj)
    have hspec := Nat.find_spec ex
    have hmin := Nat.find_min' ex ht'
    have hlt : d < Nat.find ex := by
      by_contra! he'
      exact hspec (he _ (by omega))
    exact ⟨Nat.find ex + 1, by omega, by omega,
      next_normal hd (by omega) hspec hlo⟩
  · exact ⟨d+1, by omega, by omega, hn⟩

/-- At every dyadic scale some order is nonsingular, also modulo any prime. -/
theorem dyadic (R : Type*) [CommRing R] [IsDomain R] (r l : ℕ) (hl : l ≤ 2^r) :
    ∃ m, 2^r < m ∧ m + l ≤ 3*2^r+1 ∧ (H (fun i => (w (l+i) : R)) m).det ≠ 0 := by
  classical
  let u := fun i => (w (l+i) : R)
  let S := (range (2^r+1)).filter (fun d => (H u d).det ≠ 0)
  have ex : S.Nonempty := ⟨0, by simp [S]⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image S id ex
  simp only [S, mem_filter, mem_range] at hd
  obtain ⟨m,hlo,hhi,hm⟩ := gap R r d l hl (by omega) hd.2
  refine ⟨m, ?_, by omega, hm⟩
  by_contra! he
  exact hlo.not_ge (hmax m (mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩))

/-- For shifts up to half the scale, two consecutive scales improve the bound. -/
theorem two_scales (R : Type*) [CommRing R] [IsDomain R] (r l : ℕ) (hl : l ≤ 2^r) :
    ∃ m, 2*2^r < m ∧ m + l ≤ 5*2^r ∧ (H (fun i => (w (l+i) : R)) m).det ≠ 0 := by
  classical
  let u := fun i => (w (l+i) : R)
  let S := (range (2*2^r+1)).filter (fun d => (H u d).det ≠ 0)
  have ex : S.Nonempty := ⟨0, by simp [S]⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image S id ex
  simp only [S,mem_filter,mem_range] at hd
  have aux : ∃ m, d < m ∧ m + l ≤ 5*2^r ∧ (H u m).det ≠ 0 := by
    by_cases he : d ≤ 2^r
    · obtain ⟨m,hm,hi,hu⟩ := gap R r d l hl he hd.2
      have : 0 < 2^r := by positivity
      exact ⟨m,hm,by omega,hu⟩
    · obtain ⟨m,hm,hi,hu⟩ := gap R (r+1) d l (by rw [pow_succ]; omega)
        (by rw [pow_succ]; omega) hd.2
      rw [pow_succ] at hi
      exact ⟨m,hm,by omega,hu⟩
  obtain ⟨m,hm,hi,hu⟩ := aux
  refine ⟨m, ?_,hi,hu⟩
  by_contra! he
  exact hm.not_ge (hmax m (mem_filter.mpr ⟨mem_range.mpr (by omega),hu⟩))

end Scales
#print axioms two_scales
#print axioms dyadic

namespace Parity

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

lemma fold_zero (c : Fin (d+1) → K) (h : total c = 0)
    (e : ∀ j, 2*j ≤ d → foldV c j = foldV c 0) : foldV c 0 = 0 := by
  have hsq := (fold_square c 0).resolve_right (by decide)
  change _ = foldV c 0 at hsq
  rw [← hsq]
  calc
    _ = ∑ i, foldV c 0 * c i := by
      apply sum_congr rfl
      intro i _
      rw [e _ (by omega)]
    _ = 0 := by rw [← mul_sum]; change foldV c 0 * total c = 0; rw [h,mul_zero]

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

lemma total_zero (c : Fin (d+1) → K) (hz : ∀ j, j ≤ d+1 → dot U c j = 0) :
    total c = 0 := by
  have h (t : ℕ) (ht : t ≤ 1) : (∑ i, U (t+2*i.val) * c i) = 0 := by
    rw [← square c U Fin.val t]
    apply sum_eq_zero
    intro i _
    change dot U c (t+i.val) * c i = 0
    rw [hz _ (by omega), zero_mul]
  have he := congrArg₂ (· + ·) (h 0 (by decide)) (h 1 le_rfl)
  rw [← sum_add_distrib,add_zero] at he
  rw [← he]
  apply sum_congr rfl
  intro i _
  rw [zero_add,add_comm (1:ℕ),comp,← add_mul]
  change _ = (V _ + (V _ + 1)) * _
  rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add,one_mul]

lemma sums_zero (c : Fin (d+1) → K) (hz : ∀ j, j ≤ d+1 → dot U c j = 0) :
    total (oddPart c) = 0 ∧ ∀ j, 2*j ≤ d → foldV (oddPart c) j = 0 := by
  have ht := total_zero c hz
  have hr (j : ℕ) (hj : 2*j ≤ d) : foldV c j = total (oddPart c) := by
    have he := dot_even c j
    rw [hz _ (by omega)] at he
    exact (show ∀ x y : K, 0 = x+y → x = y by decide) _ _ he
  have hf := fold_zero c ht (fun j hj => (hr j hj).trans (hr 0 (by omega)).symm)
  have ho : total (oddPart c) = 0 := (hr 0 (by omega)).symm.trans hf
  have eq (j : ℕ) (hj : 2*j ≤ d) : foldV (oddPart c) j = foldV (oddPart c) 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have he := dot_pair c j
      rw [hz _ (by omega),hz _ (by omega),ht,zero_add,zero_add] at he
      exact ((show ∀ x y : K, 0 = x+y → y = x by decide) _ _ he).trans (ih (by omega))
  exact ⟨ho, fun j hj => (eq j hj).trans (fold_zero _ ho eq)⟩

lemma no_odd (hd : (H U d).det ≠ 0) (c : Fin (d+1) → K)
    (hz : ∀ j, j ≤ d+1 → dot U c j = 0) : oddPart c = 0 := by
  obtain ⟨ho,hf⟩ := sums_zero c hz
  let b : Fin d → K := fun i => oddPart c i.succ
  have hb : b = 0 := by
    by_contra hne
    apply hd
    refine singular.mpr ⟨b,hne,?_⟩
    intro t ht
    have he (j : ℕ) (hj : 2*j ≤ d) : dot U b (2*j) = 0 := by
      rw [← hf j hj]
      unfold dot foldV
      rw [Fin.sum_univ_succ,show oddPart c 0 = 0 by simp [oddPart],mul_zero,zero_add]
      apply sum_congr rfl
      intro i _
      change U (2*j+i.val) * oddPart c i.succ = _
      unfold oddPart
      split
      · simp
      · rename_i hodd
        rw [Fin.val_succ] at hodd
        rw [show 2*j+i.val = 2*(j+i.succ.val/2) by rw [Fin.val_succ]; omega]
        rfl
    have he' (j : ℕ) (hj : 2*j ≤ d) : dot U b (2*j+1) = 0 := by
      have hsum : ∑ i, b i = 0 := by
        unfold total at ho
        rw [Fin.sum_univ_succ,show oddPart c 0 = 0 by simp [oddPart],zero_add] at ho
        exact ho
      have hplus : dot U b (2*j+1) = dot U b (2*j) + ∑ i, b i := by
        unfold dot
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        unfold b oddPart
        split
        · simp
        · have hi : i.val%2 = 0 := by simp_all only [Fin.val_succ]; omega
          rw [show 2*j+1+i.val = 2*(j+i.val/2)+1 by omega,
            show 2*j+i.val = 2*(j+i.val/2) by omega,comp,add_mul,one_mul]
          rfl
      rw [hplus,he _ hj,hsum,add_zero]
    rcases Nat.mod_two_eq_zero_or_one t with heq|heq
    · rw [show t = 2*(t/2) by omega]; exact he _ (by omega)
    · rw [show t = 2*(t/2)+1 by omega]; exact he' _ (by omega)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [oddPart]
  · exact congrFun hb j

/-- An unusually good denominator is supported on the even powers.
    Its first missed moment gives an order difference of 3 modulo 4. -/
theorem shape (hd : (H U d).det ≠ 0) (c : Fin (d+1) → K)
    (hc : c (Fin.last d) ≠ 0) {s : ℕ} (hs : d+2 ≤ s)
    (hz : ∀ j < s, dot U c j = 0) (hne : dot U c s ≠ 0) :
    d%2 = 0 ∧ (s+1-d)%4 = 3 := by
  have hlow : ∀ j, j ≤ d+1 → dot U c j = 0 := fun j hj => hz _ (by omega)
  have ho := no_odd hd c hlow
  have he (i : Fin (d+1)) (hi : i.val%2 ≠ 0) : c i = 0 := by
    have eq := congrFun ho i
    simpa [oddPart,hi] using eq
  have hde : d%2 = 0 := by
    by_contra h
    exact hc (he (Fin.last d) h)
  have hev (t : ℕ) : dot U c (2*t) = foldV c t := by
    rw [dot_even,(sums_zero c hlow).1,add_zero]
  have hpair (t : ℕ) : dot U c (2*t+1) = dot U c (2*t) := by
    have eq := dot_pair c t
    rw [total_zero c hlow,ho] at eq
    simp [foldV] at eq
    exact (show ∀ a b : K, a+b = 0 → b = a by decide) _ _ eq
  have hse : s%2 = 0 := by
    by_contra h
    apply hne
    rw [show s = 2*(s/2)+1 by omega,hpair,hz _ (by omega)]
  have hr (t : ℕ) (ht : 2*t < s) : foldV c t = 0 := (hev t).symm.trans (hz _ ht)
  let a := s/2 - d/2
  have hodd : a%2 ≠ 0 := by
    intro ha
    have hsq := (fold_square c a).resolve_right (not_not.mpr ha)
    rw [hr _ (by unfold a; omega)] at hsq
    rw [sum_eq_single (Fin.last d)] at hsq
    · apply hne
      rw [show s = 2*(a+(Fin.last d).val/2) by simp; unfold a; omega,hev]
      exact (mul_eq_zero.mp hsq).resolve_right hc
    · intro i _ hi
      by_cases hi' : i.val%2 = 0
      · have hlt : i.val ≠ d := fun h => hi (Fin.ext h)
        rw [hr _ (by unfold a; omega),zero_mul]
      · rw [he i hi',mul_zero]
    · simp
  unfold a at hodd
  exact ⟨hde,by omega⟩

lemma pad_singular {e s : ℕ} (c : Fin (d+1) → K) (hc : c (Fin.last d) ≠ 0)
    (hz : ∀ j < s, dot U c j = 0) (hl : d < e) (hh : e ≤ s) : (H U e).det = 0 := by
  let g (j : ℕ) := if hj : j < d+1 then c ⟨j,hj⟩ else 0
  let b : Fin e → K := fun j => g j.val
  apply singular.mpr
  refine ⟨b, ?_, ?_⟩
  · intro h
    have eq := congrFun h ⟨d,hl⟩
    exact hc (by simpa [b,g,Fin.last] using eq)
  · intro t ht
    have hs (m : ℕ) : dot U (fun j : Fin m => g j.val) t =
        ∑ j ∈ range m, U (t+j) * g j := Fin.sum_univ_eq_sum_range (fun j => U (t+j)*g j) m
    have hcg : c = (fun j : Fin (d+1) => g j.val) := by funext i; unfold g; rw [dif_pos i.isLt]
    rw [← hz t (by omega),hcg,hs]
    rw [hs]
    symm
    apply sum_subset (range_mono hl)
    intro i _ hi
    simp only [mem_range] at hi
    unfold g; rw [dif_neg hi, mul_zero]

/-- Classification of long gaps between *consecutive* odd orders. -/
theorem long_gap (d e : ℕ) (hd : (H U d).det ≠ 0) (he : (H U e).det ≠ 0)
    (hbetween : ∀ m, d < m → m < e → (H U m).det = 0) (hlen : d+3 ≤ e) :
    d%2 = 0 ∧ (e-d)%4 = 3 := by
  classical
  obtain ⟨c,hc,hh⟩ := singular.mp (hbetween (d+1) (by omega) (by omega))
  obtain ⟨k,hk,hz⟩ := last_nz hc
  have hkd := degree_ge (by omega) hd hh k hk hz
  rw [show k = Fin.last d by apply Fin.ext; simp; omega] at hk
  have ex : ∃ t, dot U c t ≠ 0 := by
    by_contra! hno
    exact he (pad_singular (s:=e) c hk (fun t _ => hno t) (by omega) le_rfl)
  have hlo : ∀ t < Nat.find ex, dot U c t = 0 := fun t ht => not_not.mp (Nat.find_min ex ht)
  have hspec := Nat.find_spec ex
  have hgt : d < Nat.find ex := by
    by_contra! h
    exact hspec (hh _ (by omega))
  have hn := next_normal hd hgt.le hspec hlo
  have heq : e = Nat.find ex + 1 := by
    rcases lt_trichotomy e (Nat.find ex+1) with h|h|h
    · exact (he (pad_singular c hk hlo (by omega) (by omega))).elim
    · exact h
    · exact (hn (hbetween _ (by omega) h)).elim
  rw [heq]
  exact shape hd c hk (by omega) hlo hspec

#print axioms long_gap
end Parity

namespace Reduction
abbrev F := ZMod 4

/-- An affine rectangle with even side lengths in Z/4Z. -/
def Sq (a b c d : F) : Prop := ∃ x y : F, b = a+2*x ∧ c = a+2*y ∧ d = a+2*(x+y)

lemma same (a : F) : Sq a a a a := ⟨0,0,by simp⟩

lemma sq_add {a b c d e f g h : F} (u : Sq a b c d) (v : Sq e f g h) :
    Sq (a+e) (b+f) (c+g) (d+h) := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := u
  obtain ⟨z,t,rfl,rfl,rfl⟩ := v
  exact ⟨x+z,y+t,by ring,by ring,by ring⟩

lemma sq_mul {a b c d e f g h : F} (u : Sq a b c d) (v : Sq e f g h) :
    Sq (a*e) (b*f) (c*g) (d*h) := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := u
  obtain ⟨z,t,rfl,rfl,rfl⟩ := v
  have aux (i j : F) : (a+2*i)*(e+2*j) = a*e + 2*(a*j+i*e) := by
    have hf : (4 : F) = 0 := by decide
    linear_combination (i*j)*hf
  refine ⟨a*z+x*e,a*t+y*e,aux _ _,aux _ _,?_⟩
  rw [aux]; ring

lemma sq_sum {I : Type*} [DecidableEq I] (s : Finset I) {a b c d : I → F}
    (he : ∀ i, Sq (a i) (b i) (c i) (d i)) :
    Sq (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact same _
  | @insert i s hi ih => simp only [sum_insert hi]; exact sq_add (he i) ih

lemma sq_prod {I : Type*} [DecidableEq I] (s : Finset I) {a b c d : I → F}
    (he : ∀ i, Sq (a i) (b i) (c i) (d i)) :
    Sq (∏ i ∈ s, a i) (∏ i ∈ s, b i) (∏ i ∈ s, c i) (∏ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact same _
  | @insert i s hi ih => simp only [prod_insert hi]; exact sq_mul (he i) ih

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma sq_det (A B C D : Matrix I I F) (he : ∀ i j, Sq (A i j) (B i j) (C i j) (D i j)) :
    Sq A.det B.det C.det D.det := by
  simp only [Matrix.det_apply']
  apply sq_sum
  intro σ
  apply sq_mul (same _)
  apply sq_prod
  intro i
  exact he _ _

/-- A symmetric, even perturbation away from the diagonal cancels mod four. -/
lemma perturb (A B : Matrix I I F) (ha : A.IsSymm) (hb : B.IsSymm)
    (hdiag : ∀ i, A i i = B i i) (heven : ∀ i j, ∃ x : F, B i j = A i j + 2*x) :
    B.det = A.det := by
  classical
  let := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let U : Matrix I I F := Matrix.of fun i j => if i < j then B i j else A i j
  have hs : Sq A.det U.det Uᵀ.det B.det := by
    apply sq_det
    intro i j
    obtain ⟨x,hx⟩ := heven i j
    rcases lt_trichotomy i j with l|l|l
    · refine ⟨x,0,?_⟩
      simp [U,l,l.not_gt,ha.apply i j,hx]
    · subst j; simp only [U,of_apply,transpose_apply,lt_self_iff_false,if_false,← hdiag]
      exact same _
    · refine ⟨0,x,?_⟩
      simp [U,l,l.not_gt,hb.apply i j,hx]
  rw [det_transpose] at hs
  exact (show ∀ a b d : F, Sq a b b d → d = a by unfold Sq; decide +kernel) _ _ _ hs

/-- A rank-one update has affine determinant, including at a singular matrix. -/
lemma affine (M : Matrix I I F) (u v : I → F) :
    (M + Matrix.of (fun i _ => u i + v i)).det + M.det =
      (M + Matrix.of (fun i _ => u i)).det + (M + Matrix.of (fun i _ => v i)).det := by
  let R : Matrix Unit I F := Matrix.of fun _ _ => -1
  let L (a : I → F) : Matrix I Unit F := Matrix.of fun i _ => a i
  let N := fromBlocks M (L 0) R (1 : Matrix Unit Unit F)
  let f (a : I → F) : I ⊕ Unit → F := Sum.elim a (fun _ => 1)
  let g (b : I ⊕ Unit → F) := (N.updateCol (.inr ()) b).det
  have aux (a : I → F) : g (f a) = (M + Matrix.of (fun i _ => a i)).det := by
    have hu : N.updateCol (.inr ()) (f a) = fromBlocks M (L a) R 1 := by
      ext i j
      cases i <;> cases j <;> simp [N,L,f]
    unfold g
    rw [hu,det_fromBlocks_one₂₂]
    congr 1
    ext i j
    simp [L,R,mul_apply,sub_eq_add_neg]
  have he : f (u+v) + f 0 = f u + f v := by
    funext i; cases i <;> simp [f]
  have hadd (a b : I ⊕ Unit → F) : g (a+b) = g a + g b := det_updateCol_add _ _ _ _
  have eq := congrArg g he
  rw [hadd,hadd,aux,aux,aux,aux] at eq
  have hz : (Matrix.of (fun (i _ : I) => (0 : I → F) i) : Matrix I I F) = 0 := by
    ext; rfl
  rw [hz, add_zero] at eq; exact eq

def ones (I J : Type) : Matrix I J F := Matrix.of fun _ _ => 1

lemma block_det (A : Matrix I I F) (D : Matrix J J F) :
    (fromBlocks A (ones I J) (ones J I) D).det =
    A.det * (D - ones J J).det + (A - ones I I).det * D.det -
    (A - ones I I).det * (D - ones J J).det := by
  let X := A - ones I I
  let Y := D - ones J J
  let M := fromBlocks X (0 : Matrix I J F) 0 Y
  let u : I ⊕ J → F := Sum.elim (fun _ => 1) (fun _ => 0)
  let v : I ⊕ J → F := Sum.elim (fun _ => 0) (fun _ => 1)
  have h1 : M + Matrix.of (fun i _ => u i) = fromBlocks A (ones I J) 0 Y := by
    ext i j; cases i <;> cases j <;> simp [M,u,X,ones]
  have h2 : M + Matrix.of (fun i _ => v i) = fromBlocks X 0 (ones J I) D := by
    ext i j; cases i <;> cases j <;> simp [M,v,Y,ones]
  have h3 : M + Matrix.of (fun i _ => u i + v i) = fromBlocks A (ones I J) (ones J I) D := by
    ext i j; cases i <;> cases j <;> simp [M,u,v,X,Y,ones]
  have he := affine M u v
  rw [h1,h2,h3,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₂₁ A] at he
  exact eq_sub_of_add_eq he

/-- The two subsequences used by the reduction. -/
def E (i : ℕ) : F := w (2*i)
def O (i : ℕ) : F := w (2*i+1)
def D (i : ℕ) : F := E (i+1) - E i + 2

lemma pair (i : ℕ) : ∃ x : F, E i + O i = 1 + 2*x := by
  unfold E O
  rw [← Nat.cast_add, w_pair]
  split <;> decide

lemma pair2 (i : ℕ) : E i + O i + (O i + E (i+1)) = D i := by
  obtain ⟨x,hx⟩ := pair i
  have hz : (4:F) = 0 := by decide
  unfold D
  linear_combination 2 * hx + x * hz

variable {k m n : ℕ}

def scatter (hn : n = k+m) (hm : m ≤ k) (hk : k ≤ m+1) : Fin k ⊕ Fin m → Fin n
  | Sum.inl i => ⟨2*i.val, by omega⟩
  | Sum.inr i => ⟨2*i.val+1, by omega⟩

lemma scatter_bij (hn : n = k+m) (hm : m ≤ k) (hk : k ≤ m+1) :
    Function.Bijective (scatter hn hm hk) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [hn]⟩
  intro a b h
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp [scatter] at hv ⊢ <;> omega

def copyM (hm : m ≤ k) : Matrix (Fin m) (Fin k) F :=
  Matrix.of fun i j => if Fin.castLE hm i = j then 1 else 0

lemma copy_left (hm : m ≤ k) {T : Type} (A : Matrix (Fin k) T F) (i j) :
    (copyM hm * A) i j = A (Fin.castLE hm i) j := by
  simp [copyM, mul_apply]

lemma copy_right (hm : m ≤ k) {T : Type} (A : Matrix T (Fin k) F) (i j) :
    (A * (copyM hm)ᵀ) i j = A i (Fin.castLE hm j) := by
  simp [copyM, mul_apply]

def cross (k m : ℕ) : Matrix (Fin k) (Fin m) F :=
  Matrix.of fun i j => E (i.val+j.val) + O (i.val+j.val)

theorem paired_det (hn : n = k+m) (hm : m ≤ k) (hk : k ≤ m+1) :
    (H (fun i => (w i : F)) n).det =
      (fromBlocks (H E k) (cross k m) (cross k m)ᵀ (H D m)).det := by
  let e := Equiv.ofBijective (scatter hn hm hk) (scatter_bij hn hm hk)
  let V : Matrix (Fin k) (Fin m) F := Matrix.of fun i j => O (i.val+j.val)
  let X := fromBlocks (H E k) V Vᵀ (H (fun i => E (i+1)) m)
  have he : (H (fun i => (w i : F)) n).submatrix e e = X := by
    ext i j
    cases i <;> cases j <;>
      simp only [X, V, H, submatrix_apply, e, Equiv.ofBijective_apply, scatter, of_apply,
        fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
        transpose_apply, E, O] <;> congr 2 <;> omega
  let P := fromBlocks (1 : Matrix (Fin k) (Fin k) F) (0 : Matrix (Fin k) (Fin m) F)
    (copyM hm) 1
  have hp : P.det = 1 := by simp [P]
  have hv : P * X * Pᵀ = fromBlocks (H E k) (cross k m) (cross k m)ᵀ (H D m) := by
    simp only [P, X, fromBlocks_transpose, transpose_one, transpose_zero,
      fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    ext i j
    cases i <;> cases j <;>
      simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
        copy_right, copy_left, Matrix.add_apply, cross, H, of_apply, V, transpose_apply,
        Fin.val_castLE]
    · rw [Nat.add_comm]
    · rename_i i j
      rw [Nat.add_comm j.val i.val, pair2]
  rw [← det_submatrix_equiv_self e, he, ← hv, det_mul, det_mul, det_transpose, hp,
    one_mul, mul_one]

lemma Hsymm (u : ℕ → F) (n : ℕ) : (H u n).IsSymm := by
  unfold Matrix.IsSymm; ext i j; simp [H,add_comm]

lemma remove_cross (k m : ℕ) :
    (fromBlocks (H E k) (cross k m) (cross k m)ᵀ (H D m)).det =
    (fromBlocks (H E k) (ones _ _) (ones _ _) (H D m)).det := by
  apply perturb
  · unfold Matrix.IsSymm; rw [fromBlocks_transpose, Hsymm E k, Hsymm D m]; rfl
  · unfold Matrix.IsSymm; rw [fromBlocks_transpose, Hsymm E k, Hsymm D m, transpose_transpose]
  · intro i; cases i <;> rfl
  · intro i j
    cases i <;> cases j
    · exact ⟨0,by simp⟩
    · exact pair _
    · exact pair _
    · exact ⟨0,by simp⟩

def small (u : ℕ → F) (c : F) (n : ℕ) := (H (fun i => u i - c) n).det

/-- Four determinants of half order give the original determinant modulo four. -/
theorem mod4 (n : ℕ) :
    let k := (n+1)/2
    let m := n/2
    (h n : F) = small E 0 k * small D 1 m + small E 1 k * small D 0 m -
      small E 1 k * small D 1 m := by
  dsimp only
  have hh : (h n : F) = (H (fun i => (w i : F)) n).det := by
    change Int.castRingHom F (H (fun i => (w i : ℤ)) n).det = _
    rw [RingHom.map_det]
    congr 1
  rw [hh, paired_det (k:=(n+1)/2) (m:=n/2) (by omega) (by omega) (by omega),
    remove_cross, block_det]
  simp only [small,sub_zero]
  rfl

#print axioms mod4
end Reduction

namespace Lift

variable {d : ℕ}

def basis (m : ℕ) (c : Fin (d+1) → ℤ) : Matrix (Fin (d+m)) (Fin (d+m)) ℤ :=
  Matrix.of fun i j => if j.val < d then (if i=j then 1 else 0)
    else ∑ k, if j.val-d+k.val = i.val then c k else 0

theorem unitriangular (m : ℕ) (c : Fin (d+1) → ℤ) (hc : c (Fin.last d) = 1) :
    (basis m c).det = 1 := by
  have ht : (basis m c).IsUpperTriangular := by
    intro i j h
    change j.val < i.val at h
    simp only [basis,of_apply]
    split
    · exact if_neg (by intro he; subst j; omega)
    · apply sum_eq_zero
      intro k _
      exact if_neg (by omega)
  rw [det_of_isUpperTriangular ht]
  apply prod_eq_one
  intro i _
  simp only [basis,of_apply, if_true]
  split
  · rfl
  · rw [sum_eq_single (Fin.last d)]
    · rw [Fin.val_last,if_pos (by omega),hc]
    · intro j _ hj
      have : j.val ≠ d := fun e => hj (Fin.ext e)
      exact if_neg (by omega)
    · simp

variable {m : ℕ}
lemma first (c : Fin (d+1) → ℤ) (f : ℕ → ℤ) (j : Fin d) :
    (∑ i : Fin (d+m), f i.val * basis m c i (j.castAdd m)) = f j.val := by
  simp [basis,j.isLt]

lemma last (c : Fin (d+1) → ℤ) (f : ℕ → ℤ) (j : Fin m) :
    (∑ i : Fin (d+m), f i.val * basis m c i (j.natAdd d)) = dot f c j.val := by
  simp only [basis,of_apply,Fin.val_natAdd, if_neg (show ¬d+j.val < d by omega),
    Nat.add_sub_cancel_left, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k _
  let a : Fin (d+m) := ⟨j.val+k.val,by omega⟩
  rw [sum_eq_single a]
  · rw [if_pos (by rfl)]
  · intro i _ hi
    rw [if_neg (show j.val+k.val ≠ i.val from fun h => hi (Fin.ext h.symm)),mul_zero]
  · simp

def rect (u : ℕ → ℤ) (d m : ℕ) : Matrix (Fin d) (Fin m) ℤ :=
  Matrix.of fun i j => u (i.val+j.val)

/-- Change the last m monomials to shifts of a monic polynomial c. -/
theorem change_basis (u : ℕ → ℤ) (c : Fin (d+1) → ℤ) (hc : c (Fin.last d) = 1)
    (m : ℕ) :
    let z := dot u c
    (H u (d+m)).det = (fromBlocks (H u d) (rect z d m) (rect z m d)
      (H (dot z c) m)).det := by
  intro z
  let T := basis m c
  let W := H u (d+m)
  have hw (i : Fin (d+m)) (j : Fin d) :
      (W*T) i (j.castAdd m) = u (i.val+j.val) := by
    rw [mul_apply]
    exact first c (fun t => u (i.val+t)) j
  have hz (i : Fin (d+m)) (j : Fin m) :
      (W*T) i (j.natAdd d) = z (i.val+j.val) := by
    rw [mul_apply]
    trans dot (fun t => u (i.val+t)) c j.val
    · exact last c (fun t => u (i.val+t)) j
    simp only [dot,z,add_assoc]
  let e : Fin d ⊕ Fin m ≃ Fin (d+m) := finSumFinEquiv
  have he : (Tᵀ*(W*T)).submatrix e e =
      fromBlocks (H u d) (rect z d m) (rect z m d) (H (dot z c) m) := by
    ext i j
    cases i <;> cases j <;>
      simp only [submatrix_apply,e,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
        fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
        rect,H,of_apply] <;> rw [Matrix.mul_apply] <;> simp only [transpose_apply,hw,hz]
    · rename_i i j
      simpa only [mul_comm, T] using (first (m:=m) c (fun t => u (t+j.val)) i)
    · rename_i i j
      simpa only [mul_comm, T] using (first (m:=m) c (fun t => z (t+j.val)) i)
    · rename_i i j
      rw [show z (i.val+j.val) = dot (fun t => u (t+j.val)) c i.val by
        unfold z dot; apply sum_congr rfl; intro k _
        rw [show i.val+j.val+k.val = i.val+k.val+j.val by omega]]
      simpa only [mul_comm, T] using (last c (fun t => u (t+j.val)) i)
    · rename_i i j
      rw [show dot z c (i.val+j.val) = dot (fun t => z (t+j.val)) c i.val by
        unfold dot; apply sum_congr rfl; intro k _
        rw [show i.val+j.val+k.val = i.val+k.val+j.val by omega]]
      simpa only [mul_comm, T] using (last c (fun t => z (t+j.val)) i)
  rw [← he,det_submatrix_equiv_self,det_mul,det_transpose,det_mul,
      show T.det = 1 from unitriangular m c hc,one_mul,mul_one]

def divide (p r j : ℕ) (x : ℤ) : ℤ := if j < r then x / p else x

/-- Remove a factor p from each of the first r columns of the right block.
    The resulting determinant still has all its integer information. -/
def reduced (p d r t : ℕ) (u z y : ℕ → ℤ) :=
  fromBlocks (H u d)
    (Matrix.of fun (i : Fin d) (j : Fin (r+t)) => divide p r j.val (z (i.val+j.val)))
    (rect z (r+t) d)
    (Matrix.of fun (i j : Fin (r+t)) => divide p r j.val (y (i.val+j.val)))

theorem lift_exact (u : ℕ → ℤ) (c : Fin (d+1) → ℤ) (hc : c (Fin.last d) = 1)
    (p r t : ℕ) (hz : ∀ i, i+1 < d+2*r+t → (p : ℤ) ∣ dot u c i) :
    let z := dot u c
    let y := dot z c
    (H u (d+(r+t))).det = (p : ℤ)^r * (reduced p d r t u z y).det := by
  intro z y
  have hy (i : ℕ) (hi : i+1 < 2*r+t) : (p : ℤ) ∣ y i := by
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_left (hz _ (by omega)) _
  let scale : Fin d ⊕ Fin (r+t) → ℤ :=
    Sum.elim (fun _ => 1) (fun j => if j.val < r then p else 1)
  have hs : ∏ i, scale i = (p : ℤ)^r := by
    rw [Fintype.prod_sum_type,Fin.prod_univ_add]
    simp [scale,show ∀ j : Fin t, ¬r+j.val < r from fun j => by omega]
  have aux (j : ℕ) (x : ℤ) (hx : j < r → (p : ℤ) ∣ x) :
      x = (if j < r then (p : ℤ) else 1) * divide p r j x := by
    unfold divide
    split
    · rw [mul_comm,Int.ediv_mul_cancel (hx (by assumption))]
    · simp
  rw [change_basis u c hc (r+t)]
  rw [← hs,← det_mul_row]
  congr 1
  ext i j
  cases i <;> cases j <;> simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,reduced,scale,Sum.elim_inl,Sum.elim_inr,
    rect,H,of_apply,one_mul]
  · rename_i i j
    exact aux j.val (z (i.val+j.val)) (fun h => hz (i.val+j.val) (by omega))
  · rfl
  · rename_i i j
    exact aux j.val (y (i.val+j.val)) (fun h => hy (i.val+j.val) (by omega))

/-- Modulo p, the remaining determinant splits into the old leading minor
    and two small Hankel determinants inside the gap. -/
theorem lift_mod (u : ℕ → ℤ) (c : Fin (d+1) → ℤ) (p r t : ℕ)
    (hz : ∀ i, i+1 < d+2*r+t → (p : ℤ) ∣ dot u c i) :
    let z := dot u c
    let y := dot z c
    ((reduced p d r t u z y).det : ZMod p) =
      ((H u d).det : ZMod p) *
      ((H (fun i => y i / (p:ℤ)) r).det : ZMod p) *
      ((H (fun i => y (2*r+i)) t).det : ZMod p) := by
  intro z y
  have hy (i : ℕ) (hi : i+1 < 2*r+t) : (y i : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_left (hz _ (by omega)) _
  let f := Int.castRingHom (ZMod p)
  let B := Matrix.of fun (i : Fin d) (j : Fin (r+t)) =>
    f (divide p r j.val (z (i.val+j.val)))
  let C := Matrix.of fun (i j : Fin (r+t)) => f (divide p r j.val (y (i.val+j.val)))
  have h1 : f.mapMatrix (reduced p d r t u z y) =
      fromBlocks (f.mapMatrix (H u d)) B 0 C := by
    ext i j
    cases i <;> cases j <;> try rfl
    rename_i i j
    change (z (i.val+j.val) : ZMod p) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hz _ (by omega)
  let e : Fin r ⊕ Fin t ≃ Fin (r+t) := finSumFinEquiv
  let L := Matrix.of fun (i : Fin t) (j : Fin r) => f (y (r+i.val+j.val) / (p:ℤ))
  have h2 : C.submatrix e e =
      fromBlocks (f.mapMatrix (H (fun i => y i / (p : ℤ)) r)) 0 L
        (f.mapMatrix (H (fun i => y (2*r+i)) t)) := by
    ext i j
    cases i <;> cases j <;> simp only [C,L,submatrix_apply,e,finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd,of_apply,divide,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      RingHom.mapMatrix_apply,Matrix.map_apply,H,Matrix.zero_apply] <;> split_ifs <;> first | rfl | omega | skip
    · exact hy _ (by omega)
    · rename_i i j hneg
      rw [show r+i.val+(r+j.val) = 2*r+(i.val+j.val) by omega]
  change f _ = f _ * f _ * f _
  rw [RingHom.map_det, h1,det_fromBlocks_zero₂₁,← det_submatrix_equiv_self e C,h2,
    det_fromBlocks_zero₁₂,← mul_assoc,← RingHom.map_det,← RingHom.map_det,← RingHom.map_det]

/-- A nonzero result in the smaller test certifies nonvanishing over ℤ. -/
theorem lift_nonzero (u : ℕ → ℤ) (c : Fin (d+1) → ℤ) (hc : c (Fin.last d) = 1)
    (p r t : ℕ) (hp : p ≠ 0)
    (hz : ∀ i, i+1 < d+2*r+t → (p : ℤ) ∣ dot u c i)
    (test : let y := dot (dot u c) c
            ((H u d).det : ZMod p) *
            ((H (fun i => y i / (p:ℤ)) r).det : ZMod p) *
            ((H (fun i => y (2*r+i)) t).det : ZMod p) ≠ 0) :
    (H u (d+(r+t))).det ≠ 0 := by
  rw [lift_exact u c hc p r t hz]
  refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp)) ?_
  intro h0
  have he := lift_mod u c p r t hz
  dsimp only at he
  rw [h0,Int.cast_zero] at he
  exact test he.symm

#print axioms lift_exact
#print axioms lift_mod
#print axioms lift_nonzero
end Lift

/-- Every fixed shift has arbitrarily large nonsingular orders in each
    integral domain. Taking R = ℤ gives the unbounded integer statement. -/
theorem unbounded (R : Type*) [CommRing R] [IsDomain R] (l N : ℕ) :
    ∃ m, N < m ∧ (H (fun i => (w (l+i) : R)) m).det ≠ 0 := by
  have hq : N+l < 2^(N+l) := Nat.lt_two_pow_self
  obtain ⟨m,hm,_,he⟩ := two_scales R (N+l) l (by omega)
  exact ⟨m,by omega,he⟩

theorem h_mod_two (n : ℕ) : (h n : ZMod 2) = (H Parity.U n).det := by
  change Int.castRingHom (ZMod 2) (H (fun i => (w i : ℤ)) n).det = _
  rw [RingHom.map_det]
  congr 1

/-- The parity gap theorem stated directly for the integer determinants. -/
theorem gap_shape (d e : ℕ) (hd : ¬ 2 ∣ h d) (he : ¬ 2 ∣ h e)
    (hz : ∀ j, d < j → j < e → 2 ∣ h j) (hl : d+3 ≤ e) :
    d%2 = 0 ∧ (e-d)%4 = 3 := by
  apply Parity.long_gap d e _ _ _ hl
  · rw [← h_mod_two, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hd
  · rw [← h_mod_two, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using he
  · intro j h1 h2
    rw [← h_mod_two, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hz j h1 h2

/-- Guaranteed powers of two inside an interval of even determinants.
    No assumption of integer nonvanishing is required. -/
theorem gap_divisibility (d n e : ℕ) (hd : ¬ 2 ∣ h d)
    (hz : ∀ j, d < j → j < e → 2 ∣ h j) (h1 : d < n) (h2 : n < e) :
    (2 : ℤ) ^ min (n-d) (e-n) ∣ h n := by
  classical
  have hd' : (H Parity.U d).det ≠ 0 := by
    rw [← h_mod_two, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hd
  have hz' (j : ℕ) (hl : d < j) (hu : j < e) : (H Parity.U j).det = 0 := by
    rw [← h_mod_two, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hz j hl hu
  obtain ⟨v,hv,hh⟩ := singular.mp (hz' (d+1) (by omega) (by omega))
  obtain ⟨k,hk,hk'⟩ := last_nz hv
  have hkd := degree_ge (by omega) hd' hh k hk hk'
  rw [show k = Fin.last d by apply Fin.ext; simp; omega] at hk
  have high (i : ℕ) (hi : i+1 < e) : dot Parity.U v i = 0 := by
    by_contra he
    have ex : ∃ t, dot Parity.U v t ≠ 0 := ⟨i,he⟩
    have hlo : ∀ t < Nat.find ex, dot Parity.U v t = 0 :=
      fun t ht => not_not.mp (Nat.find_min ex ht)
    have hspec := Nat.find_spec ex
    have hgt : d < Nat.find ex := by
      by_contra! hu
      exact hspec (hh _ (by omega))
    have hle := Nat.find_min' ex he
    exact next_normal hd' hgt.le hspec hlo (hz' _ (by omega) (by omega))
  let c : Fin (d+1) → ℤ := fun i => (v i).val
  let u (j : ℕ) := (w j : ℤ)
  have hc : c (Fin.last d) = 1 := by
    exact (show ∀ a : ZMod 2, a ≠ 0 → (a.val : ℤ) = 1 by decide) _ hk
  let r := min (n-d) (e-n)
  let t := n-d-r
  have hz'' (i : ℕ) (hi : i+1 < d+2*r+t) : ((2 : ℕ) : ℤ) ∣ dot u c i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← high i (by unfold t r at *; omega)]
    simp [dot, u, c, Parity.U]
  have hlift := Lift.lift_exact u c hc 2 r t hz''
  have hn : n = d+(r+t) := by unfold t r; omega
  change (2:ℤ)^r ∣ (H u n).det
  rw [hn,hlift]
  exact dvd_mul_right _ _

#print axioms unbounded
#print axioms gap_shape
#print axioms gap_divisibility
section Jacobi
variable {R : Type*} [CommRing R] [IsDomain R]

/-- A local test for the Jacobi recurrence. The row r (i+1) represents
    the moments of the monic polynomial of degree i. -/
theorem jacobi {N : ℕ} (u : ℕ → R) (r : ℕ → ℕ → R) (a b : ℕ → R)
    (r0 : ∀ j, r 0 j = 0) (r1 : ∀ j < 2*N, r 1 j = u j)
    (step : ∀ i, i+1 < N → ∀ j,
      r (i+2) j = r (i+1) (j+1) + a i * r (i+1) j + b i * r i j)
    (init : r 1 0 ≠ 0)
    (test : ∀ i, i+1 < N →
      r (i+2) (i+1) ≠ 0 ∧ r (i+2) i = 0 ∧ (i ≠ 0 → r (i+2) (i-1) = 0))
    {n : ℕ} (hn : n ≤ N) : (H u n).det ≠ 0 := by
  have tri : ∀ i, i ≤ N → ∀ j, j+1 < i → r i j = 0 := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero => intros; omega
    | one => intros; omega
    | more i hi hi' =>
      intro h j hj
      have ht := test i (by omega)
      by_cases he : j = i
      · exact he ▸ ht.2.1
      by_cases he' : j = i-1
      · rw [he']; exact ht.2.2 (by omega)
      rw [step _ (by omega), hi' (by omega) _ (by omega),
        hi' (by omega) _ (by omega), hi (by omega) _ (by omega)]
      simp
  intro e
  obtain ⟨c, hc, hz⟩ := singular.mp e
  obtain ⟨k, hk, hk'⟩ := last_nz hc
  have orth : ∀ i t, i+t ≤ n → dot (r i) c t = 0 := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero => intros; simp [dot,r0]
    | one =>
      intro t ht
      rw [← hz t (by omega)]
      apply sum_congr rfl
      intro j _
      rw [r1 _ (by omega)]
    | more i hi hi' =>
      intro t ht
      have eq : dot (r (i+2)) c t =
          dot (r (i+1)) c (t+1) + a i * dot (r (i+1)) c t + b i * dot (r i) c t := by
        simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro j _
        rw [step _ (by omega), show t + j.val + 1 = t+1+j.val by omega]
        ring
      rw [eq, hi' _ (by omega), hi' _ (by omega), hi _ (by omega)]
      simp
  have hz' := orth (k.val+1) 0 (by omega)
  rw [dot_last k hk' (fun i hi => tri _ (by omega) _ (by omega)), zero_add] at hz'
  have hp : r (k.val+1) k.val ≠ 0 := by
    cases he : k.val with
    | zero => exact init
    | succ i => exact (test i (by omega)).1
  exact mul_ne_zero hp hk hz'

end Jacobi

namespace Cert

/- Base 2^4608 leaves room for 511 unnormalized steps.
   All calculations use natural numbers, without any digit cancellation. -/
def E := 4608
def base := 2^E
theorem base_pos : 0 < base := by unfold base; positivity

def digit (x j : ℕ) := x / base^j % base

theorem digit_shift (x j : ℕ) : digit (x >>> E) j = digit x (j+1) := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
  rfl

theorem digit_add (x y z a b : ℕ)
    (h : ∀ j, digit x j + a * digit y j + b * digit z j < base) (j : ℕ) :
    digit (x+a*y+b*z) j = digit x j + a * digit y j + b * digit z j := by
  let q (r i : ℕ) := r / base^i
  let f (i : ℕ) := q x i + a * q y i + b * q z i
  let g (i : ℕ) := digit x i + a * digit y i + b * digit z i
  have dec (r i : ℕ) : q r i = digit r i + base * q r (i+1) := by
    unfold q digit
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  have aux (i : ℕ) : f i = g i + base * f (i+1) := by
    unfold f g
    rw [dec x i, dec y i, dec z i]
    ring
  have quot : (x+a*y+b*z) / base^j = f j := by
    induction j with
    | zero => simp [f,q]
    | succ j ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, aux j, Nat.add_mul_div_left _ _ base_pos,
        Nat.div_eq_of_lt (show g j < base from h j), zero_add]
  unfold digit
  rw [quot, aux j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show g j < base from h j)]
  rfl

/-- Reading the two halves of the encoding of a substituted letter. -/
theorem digit_low {x y m j : ℕ} (hj : j < m) :
    digit (x + y * base^m) j = digit x j := by
  have q (z : ℕ) : digit z j = z % (base^j * base) / base^j :=
    (Nat.mod_mul_right_div_self z (base^j) base).symm
  rw [q, q, ← pow_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_right (Nat.pow_dvd_pow base hj) y), add_zero, Nat.mod_mod]

theorem digit_high {x y m j : ℕ} (hx : x < base^m) (hj : m ≤ j) :
    digit (x + y * base^m) j = digit y (j-m) := by
  unfold digit
  rw [show base^j = base^m * base^(j-m) by rw [← pow_add, Nat.add_sub_of_le hj],
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (pow_pos base_pos m),
    Nat.div_eq_of_lt hx, zero_add]

def pack : ℕ → ℕ → ℕ
  | 0, c => c
  | n+1, c => pack n (fstL c) + (pack n (sndL c) <<< (E * 2^n))

theorem pack_eq (n c : ℕ) :
    pack (n+1) c = pack n (fstL c) + pack n (sndL c) * base^(2^n) := by
  rw [pack, Nat.shiftLeft_eq, pow_mul]
  rfl

theorem pack_lt (n i : ℕ) : pack n (w i) < base^(2^n) := by
  induction n generalizing i with
  | zero =>
    rw [pack, pow_zero, pow_one]
    exact lt_of_le_of_lt (w_range i).2 (by decide +kernel)
  | succ n ih =>
    rw [pack_eq, ← w_even, ← w_odd, pow_succ, mul_two, pow_add]
    apply lt_of_lt_of_le (Nat.add_lt_add_right (ih (2*i)) _)
    rw [add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (ih (2*i+1))

theorem pack_digit (n i j : ℕ) :
    digit (pack n (w i)) j = if j < 2^n then w (i*2^n+j) else 0 := by
  induction n generalizing i j with
  | zero =>
    rw [pack, pow_zero, mul_one]
    cases j with
    | zero =>
      simp only [digit,pow_zero,Nat.div_one, Nat.zero_lt_one, if_true, add_zero]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (w_range i).2 (by decide +kernel))
    | succ j =>
      have hl : w i < base^(j+1) := lt_of_lt_of_le
        (show w i < base^1 by simpa [pack] using pack_lt 0 i)
        (Nat.pow_le_pow_right base_pos (by omega))
      simp [digit, Nat.div_eq_of_lt hl]
  | succ n ih =>
    rw [pack_eq, ← w_even, ← w_odd, pow_succ]
    by_cases hj : j < 2^n
    · rw [digit_low hj, ih, if_pos hj, if_pos (by omega)]
      congr 1; ring
    · rw [digit_high (pack_lt n _) (by omega), ih,
        show (2*i+1)*2^n+(j-2^n) = i*(2^n*2)+j by
          rw [add_mul, one_mul, mul_assoc, mul_left_comm, mul_comm (2:ℕ) (2^n)]
          omega]
      split_ifs <;> first | rfl | omega

/- The little-endian bytes of A and B are proposed Jacobi coefficients.
   The certificate proof checks their consequences without assuming how
   they were found. -/
def A : ℕ := 2765936147949731526600315253104620024492408794310785780823274452567526727660139502623099299785019020716114924796375943839416466897685883041766083622961551314014344806347774111323367418279332022667755191170377958689705072540497411586102739748301929542265506529516737316230766662567454614966827800019724974903469030139089920234213852896156824135065851463390756217070434823610440188425901378067408633425370050288858252351858324808420328736603187315506779499596983811650875703528626253015097035919994733623944326510421038850574392756839194116908924488257289935990371741570602673931858281581830719555127699245741645086115249463872516789983580831089824146945517681494697206421061997481602870436168538209214136152993505541686408595417501054995847206315505623829274470378321554273711037840407093758219386985377442540612814438908457663296291626594895395053004792274412773133665018257516205451640711993560228291127068557828823917529389835339899351275455792335403626831340178629802790679138808941430850398569755025686508896120943020840334461731834681166508953783129219023770044671695121037443111273016868626132549560407971652759015506895492559924464772486477995805295830889021658287150543112334616642248464801009245480838743763360855941545977
def B : ℕ := 2304158461387026455051398842200561545851218130435146693550070818911116150195470548246423386501335046905432692463726144654286883368442460458701482672168208342596332132459040294127955699129738369794698284971473123789286928955846041993592558924773582129011955238666185672305537200017464859797231151849457772655513001219573044773802800501123273025400945280467899123863703891888099913966811779510622004333270323850747646939520207548374588595069900676657221225148785548391162951576555833334221013570092016946972558268179917917790966092134581436061464738923914403784578558524986901336260514216404825751884353466454306119528098706819397868815335651043757653872087230754251376700620351998070532497793424208406962654011579174599463716725124499288924508146458531789820097979783655416428414049073436191462434674649987272933615251573829951962354468187464874423293086657293823540572929116500687223508574919185739876887112864824669752876565492017972193095857576437573136216760500573848054047407336954703748935800287283472471975531158335286787294469141333602607388516114222892626877714092880280436766026708600580667081903168667940861598278207243996394680271836973012976149447894765602511675503606641008646523812684396977864991990497479273803022848
def coef (a i : ℕ) := (a >>> (8*i)) % 256
def elt (r i : ℕ) := ((r >>> (E*i)) % (2^E)) % 251
def check (i r : ℕ) : Bool := elt r (i+1) != 0 && elt r i == 0 && (i == 0 || elt r (i-1) == 0)
def loop : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, i, s, r =>
    let t := (r >>> E) + coef A i * r + coef B i * s
    check i t && loop n (i+1) r t

def row : ℕ → ℕ
  | 0 => 0
  | 1 => pack 10 1
  | i+2 => (row (i+1) >>> E) + coef A i * row (i+1) + coef B i * row i

theorem coef_lt (a i : ℕ) : coef a i ≤ 255 := Nat.lt_succ_iff.mp
  (Nat.mod_lt _ (show 0 < 256 by decide))

theorem row1 (j : ℕ) : digit (row 1) j = if j < 1024 then w j else 0 := by
  have he := pack_digit 10 0 j
  rw [show w 0 = 1 by rw [w], zero_mul, zero_add] at he
  exact he

def bound (i : ℕ) := 4 * 512^(i-1)

set_option exponentiation.threshold 5000 in
theorem carry (i : ℕ) (hi : i < 511)
    (ha : ∀ j, digit (row i) j ≤ bound i)
    (hb : ∀ j, digit (row (i+1)) j ≤ bound (i+1)) (j : ℕ) :
    digit (row (i+1) >>> E) j + coef A i * digit (row (i+1)) j
      + coef B i * digit (row i) j ≤ bound (i+2) ∧ bound (i+2) < base := by
  have hmon : bound i ≤ bound (i+1) :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega))
  rw [digit_shift]
  constructor
  · calc
      _ ≤ bound (i+1) + 255 * bound (i+1) + 255 * bound (i+1) :=
        Nat.add_le_add (Nat.add_le_add (hb _) (Nat.mul_le_mul (coef_lt _ _) (hb _)))
          (Nat.mul_le_mul (coef_lt _ _) ((ha _).trans hmon))
      _ ≤ bound (i+2) := by
        simp only [bound, show i+2-1 = i+1 by omega, Nat.add_sub_cancel, pow_succ]
        omega
  · exact lt_of_le_of_lt (show bound (i+2) ≤ bound 512 from
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega))) (by decide +kernel)

theorem row_bound (i : ℕ) (hi : i ≤ 512) (j : ℕ) : digit (row i) j ≤ bound i := by
  induction i using Nat.twoStepInduction generalizing j with
  | zero => simp [digit,row]
  | one =>
    rw [row1]
    split
    · exact (w_range _).2
    · exact Nat.zero_le _
  | more i ha hb =>
    have hcar := carry i (by omega) (ha (by omega)) (hb (by omega))
    rw [row, digit_add _ _ _ _ _ (fun k => (hcar k).1.trans_lt (hcar k).2)]
    exact (hcar j).1

def r (i j : ℕ) : ZMod 251 := digit (row i) j

theorem row_step (i : ℕ) (hi : i+1 < 512) (j : ℕ) :
    r (i+2) j = r (i+1) (j+1) + (coef A i : ZMod 251) * r (i+1) j +
      (coef B i : ZMod 251) * r i j := by
  have hcar := carry i (by omega) (row_bound i (by omega)) (row_bound (i+1) (by omega))
  unfold r
  rw [row, digit_add _ _ _ _ _ (fun k => (hcar k).1.trans_lt (hcar k).2), digit_shift]
  push_cast
  rfl

theorem loop_spec (n i : ℕ) (hl : loop n i (row i) (row (i+1)) = true) :
    ∀ k, i ≤ k → k < i+n → check k (row (k+2)) = true := by
  induction n generalizing i with
  | zero => intros; omega
  | succ n ih =>
    rw [loop] at hl
    change (check i (row (i+2)) && loop n (i+1) (row (i+1)) (row (i+2))) = true at hl
    obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp hl
    intro k hk hk'
    by_cases he : k = i
    · subst k; exact h1
    exact ih _ h2 k (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem arithmetic : loop 511 0 0 (pack 10 1) = true := by decide +kernel

theorem elt_zero (i j : ℕ) : elt (row i) j = 0 ↔ r i j = 0 := by
  unfold elt r digit
  rw [Nat.shiftRight_eq_div_pow, pow_mul, ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_mod_eq_zero]
  rfl

theorem row_test (i : ℕ) (hi : i+1 < 512) :
    r (i+2) (i+1) ≠ 0 ∧ r (i+2) i = 0 ∧ (i ≠ 0 → r (i+2) (i-1) = 0) := by
  have hcheck := loop_spec 511 0 arithmetic i (by omega) (by omega)
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    Ne, elt_zero] at hcheck
  exact ⟨hcheck.1.1,hcheck.1.2,fun hne => hcheck.2.resolve_left hne⟩

instance prime251 : Fact (Nat.Prime 251) := ⟨by norm_num⟩

theorem mod251 (n : ℕ) (hn : n ≤ 512) :
    (H (fun i => (w i : ZMod 251)) n).det ≠ 0 := by
  refine jacobi (N := 512) _ r (fun i => ↑(coef A i)) (fun i => ↑(coef B i))
    ?_ ?_ row_step ?_ row_test hn
  · intro j; simp [r,row,digit]
  · intro j hj; unfold r; rw [row1,if_pos (by omega)]
  · unfold r; rw [row1, if_pos (by decide), w]; norm_num

end Cert

theorem verified512 (n : ℕ) (hn : n ≤ 512) : h n ≠ 0 := by
  intro he
  have hm := congrArg (Int.castRingHom (ZMod 251)) he
  rw [h, RingHom.map_det, map_zero] at hm
  apply Cert.mod251 n hn
  convert hm using 2
  ext i j
  simp [RingHom.mapMatrix_apply,H]

#print axioms jacobi
#print axioms Cert.arithmetic
#print axioms Cert.mod251
#print axioms verified512
end Shallit
