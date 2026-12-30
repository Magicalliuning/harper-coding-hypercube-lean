module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic

public section

namespace HarperCoding

/-- Vertices of the `n`-dimensional hypercube `Q_n = {0, 1}^n`. -/
abbrev Vertex (n : ℕ) := Fin n → Bool

/-- Functions on oriented edges of `Q_n`, represented on `(i, x)` where `x i = false` is the
lower endpoint `e^-` and `Function.update x i true` is the upper endpoint `e^+`. -/
abbrev EdgeFn (n : ℕ) := Fin n → Vertex n → ℝ

/-- The binary numbering `bin(x) = ∑_{i=0}^{n-1} 2^i x_i` as a natural number. -/
@[expose] def binNat {n : ℕ} (x : Vertex n) : ℕ :=
  ∑ i : Fin n, (x i).toNat * 2 ^ (i : ℕ)

/-- The binary numbering `bin(x)` viewed as a real number. -/
@[expose] def binVal {n : ℕ} (x : Vertex n) : ℝ :=
  (binNat x : ℝ)

/-- Sum of an edge function over all undirected edges of `Q_n` (indexed by direction `i` and
lower endpoint `x` with `x i = false`). -/
@[expose] def edgeSum {n : ℕ} (g : Fin n → Vertex n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ x : Vertex n,
    match x i with
    | false => g i x
    | true => 0

/-- Discrete gradient `D : ℝ^V → ℝ^E`, `(D u)(e) = u(e^+) - u(e^-)`. -/
@[expose] def D {n : ℕ} (u : Vertex n → ℝ) : EdgeFn n :=
  fun i x => u (Function.update x i true) - u (Function.update x i false)

/-- Adjoint divergence operator `D* : ℝ^E → ℝ^V`. -/
@[expose] def Dstar {n : ℕ} (p : EdgeFn n) : Vertex n → ℝ :=
  fun x => ∑ i : Fin n,
    match x i with
    | true => p i (Function.update x i false)
    | false => -p i x

/-- Edge inner product `⟨p, q⟩_E`. -/
@[expose] def edgeIP {n : ℕ} (p q : EdgeFn n) : ℝ :=
  edgeSum (fun i x => p i x * q i x)

/-- Squared Euclidean norm `‖p‖_2^2` on `ℝ^E`. -/
@[expose] def edgeNormSq {n : ℕ} (p : EdgeFn n) : ℝ :=
  edgeSum (fun i x => (p i x) ^ 2)

/-- Vertex inner product `⟨u, v⟩_V`. -/
@[expose] def vertIP {n : ℕ} (u v : Vertex n → ℝ) : ℝ :=
  ∑ x : Vertex n, u x * v x

/-- Squared Euclidean norm `‖u‖_2^2` on `ℝ^V`. -/
@[expose] def vertNormSq {n : ℕ} (u : Vertex n → ℝ) : ℝ :=
  ∑ x : Vertex n, (u x) ^ 2

/-- Energy `E_r(f) = ∑_{e ∈ E} |f(e^+) - f(e^-)|^r`. -/
@[expose] noncomputable def E_r {n : ℕ} (r : ℝ) (f : Vertex n → ℝ) : ℝ :=
  edgeSum (fun i x => |f (Function.update x i true) - f x| ^ r)

/-- Total variation energy `E_1(f) = ∑_{e ∈ E} |f(e^+) - f(e^-)|`. -/
@[expose] def E1 {n : ℕ} (f : Vertex n → ℝ) : ℝ :=
  edgeSum (fun i x => |f (Function.update x i true) - f x|)

/-- Quadratic energy `E_2(f) = ∑_{e ∈ E} (f(e^+) - f(e^-))^2`. -/
@[expose] def E2 {n : ℕ} (f : Vertex n → ℝ) : ℝ :=
  edgeSum (fun i x => (f (Function.update x i true) - f x) ^ 2)

/-- Huber cost `Φ_t(a) = 2 |a| min(|a|, t) - (min(|a|, t))^2`. -/
@[expose] def huberPhi (t a : ℝ) : ℝ :=
  2 * |a| * min |a| t - (min |a| t) ^ 2

/-- Huber energy `H_t(f) = ∑_{e ∈ E} Φ_t(f(e^+) - f(e^-))`. -/
@[expose] def H_t {n : ℕ} (t : ℝ) (f : Vertex n → ℝ) : ℝ :=
  edgeSum (fun i x => huberPhi t (f (Function.update x i true) - f x))

/-- Objective inside the definition of `V_t(f)`. -/
@[expose] def V_obj {n : ℕ} (t : ℝ) (f h : Vertex n → ℝ) : ℝ :=
  2 * vertNormSq (fun x => f x - h x) + 2 * t * E1 h

/-- Variational energy `V_t(f) = inf_h {2 ‖f - h‖_2^2 + 2 t E_1(h)}`. -/
@[expose] noncomputable def V_t {n : ℕ} (t : ℝ) (f : Vertex n → ℝ) : ℝ :=
  sInf (Set.range (V_obj t f))

/-- A function `f : V → ℝ` is affine if `f(x) = c + ∑_i a_i x_i`. -/
@[expose] def IsAffine {n : ℕ} (f : Vertex n → ℝ) : Prop :=
  ∃ (c : ℝ) (a : Fin n → ℝ), ∀ x : Vertex n, f x = c + ∑ i : Fin n, a i * ((x i).toNat : ℝ)

/-- Coordinate-flipping involution on `Q_n`. -/
@[expose] def flipCoord {n : ℕ} (i : Fin n) (x : Vertex n) : Vertex n :=
  Function.update x i (!(x i))

lemma flipCoord_involutive {n : ℕ} (i : Fin n) : Function.Involutive (flipCoord i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst h; simp [flipCoord]
  · simp [flipCoord, h]

/-- Coordinate-flipping equivalence on `Q_n`. -/
@[expose] def flipCoordEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Vertex n) :=
  (flipCoord_involutive i).toPerm (flipCoord i)

@[simp] lemma flipCoordEquiv_apply {n : ℕ} (i : Fin n) (x : Vertex n) :
    flipCoordEquiv i x = flipCoord i x := by rfl

@[simp] lemma flipCoord_apply_same {n : ℕ} (i : Fin n) (x : Vertex n) :
    flipCoord i x i = !(x i) := by
  simp [flipCoord]

@[simp] lemma flipCoord_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : Vertex n) :
    flipCoord i x j = x j := by
  simp [flipCoord, h]

lemma update_self_eq {n : ℕ} (x : Vertex n) (i : Fin n) {b : Bool} (h : x i = b) :
    Function.update x i b = x := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [h]
  · simp [hji]

lemma update_update_comm {n : ℕ} (x : Vertex n) {i j : Fin n} (hij : i ≠ j) (a b : Bool) :
    Function.update (Function.update x i a) j b = Function.update (Function.update x j b) i a := by
  funext k
  by_cases hk1 : k = j
  · subst hk1; simp [hij.symm]
  · by_cases hk2 : k = i
    · subst hk2; simp [hk1]
    · simp [hk1, hk2]

/-! ### Binary numbering bijection `binEquiv` -/

lemma binNat_lt {n : ℕ} (x : Vertex n) : binNat x < 2 ^ n := by
  induction n with
  | zero => simp [binNat]
  | succ m ih =>
    unfold binNat
    rw [Fin.sum_univ_castSucc]
    have hlo : binNat (fun j : Fin m => x j.castSucc) < 2 ^ m := ih _
    unfold binNat at hlo
    dsimp only at hlo
    have hlast : (x (Fin.last m)).toNat * 2 ^ m ≤ 2 ^ m := by
      cases x (Fin.last m) <;> simp
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

lemma binNat_testBit {n : ℕ} (x : Vertex n) (i : Fin n) :
    (binNat x).testBit (i : ℕ) = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have hsplit : binNat x = binNat (fun j : Fin m => x j.castSucc) +
        (x (Fin.last m)).toNat * 2 ^ m := by
      unfold binNat
      rw [Fin.sum_univ_castSucc]
      simp
    set lo := binNat (fun j : Fin m => x j.castSucc)
    have hlo : lo < 2 ^ m := binNat_lt _
    rw [hsplit]
    refine i.lastCases ?_ (fun j => ?_)
    · simp only [Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
      rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ m), Nat.div_eq_of_lt hlo, zero_add]
      cases x (Fin.last m) <;> decide
    · simp only [Fin.val_castSucc]
      have hjm : (j : ℕ) < m := j.isLt
      have hpow : 2 ^ m = 2 ^ (j : ℕ) * 2 ^ (m - (j : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjm)]
      have heven : 2 ∣ 2 ^ (m - (j : ℕ)) := by
        have h1 : 1 ≤ m - (j : ℕ) := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h1
        rw [hk, pow_succ]
        exact dvd_mul_left 2 _
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rw [hpow, ← mul_assoc, Nat.mul_comm ((x (Fin.last m)).toNat) (2 ^ (j : ℕ)),
        mul_assoc, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ (j : ℕ))]
      obtain ⟨r, hr⟩ := heven
      rw [hr]
      have hmod : (lo / 2 ^ (j : ℕ) + (x (Fin.last m)).toNat * (2 * r)) % 2 =
          (lo / 2 ^ (j : ℕ)) % 2 := by
        have : (x (Fin.last m)).toNat * (2 * r) = 2 * ((x (Fin.last m)).toNat * r) := by ring
        rw [this, Nat.add_mul_mod_self_left]
      rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq]
      exact ih (fun k : Fin m => x k.castSucc) j

lemma binNat_of_testBit (n : ℕ) (k : Fin (2 ^ n)) :
    binNat (fun i : Fin n => (k : ℕ).testBit (i : ℕ)) = (k : ℕ) := by
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < n
  · exact binNat_testBit (fun i : Fin n => (k : ℕ).testBit (i : ℕ)) ⟨m, hm⟩
  · have hge : n ≤ m := Nat.le_of_not_lt hm
    have hpow : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hge
    have h1 : binNat (fun i : Fin n => (k : ℕ).testBit (i : ℕ)) < 2 ^ m :=
      lt_of_lt_of_le (binNat_lt _) hpow
    have h2 : (k : ℕ) < 2 ^ m := lt_of_lt_of_le k.isLt hpow
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- The binary numbering equivalence `Vertex n ≃ Fin (2 ^ n)`. -/
@[expose] def binEquiv (n : ℕ) : Vertex n ≃ Fin (2 ^ n) where
  toFun x := ⟨binNat x, binNat_lt x⟩
  invFun k := fun i => (k : ℕ).testBit (i : ℕ)
  left_inv x := by
    funext i
    exact binNat_testBit x i
  right_inv k := by
    apply Fin.ext
    exact binNat_of_testBit n k

lemma binNat_update_true {n : ℕ} (x : Vertex n) (i : Fin n) (hx : x i = false) :
    binNat (Function.update x i true) = binNat x + 2 ^ (i : ℕ) := by
  unfold binNat
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, (Function.update x i true j).toNat * 2 ^ (j : ℕ) =
      ∑ j ∈ Finset.univ.erase i, (x j).toNat * 2 ^ (j : ℕ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hji]
  rw [hsum]
  simp [hx]
  ring

lemma binVal_update_true {n : ℕ} (x : Vertex n) (i : Fin n) (hx : x i = false) :
    binVal (Function.update x i true) - binVal x = (2 : ℝ) ^ (i : ℕ) := by
  unfold binVal
  rw [binNat_update_true x i hx]
  push_cast
  ring

lemma binVal_isAffine (n : ℕ) : IsAffine (binVal (n := n)) := by
  refine ⟨0, fun i => (2 : ℝ) ^ (i : ℕ), fun x => ?_⟩
  simp only [binVal, binNat, zero_add]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ### Huber loss properties -/

lemma huberPhi_eq_sq {t a : ℝ} (h : |a| ≤ t) : huberPhi t a = a ^ 2 := by
  unfold huberPhi
  rw [min_eq_left h]
  have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
  nlinarith [hsq]

lemma huberPhi_eq_lin {t a : ℝ} (h : t ≤ |a|) : huberPhi t a = 2 * t * |a| - t ^ 2 := by
  unfold huberPhi
  rw [min_eq_right h]
  ring

lemma huberPhi_nonneg {t a : ℝ} (ht : 0 ≤ t) : 0 ≤ huberPhi t a := by
  by_cases h : |a| ≤ t
  · rw [huberPhi_eq_sq h]; positivity
  · push Not at h
    rw [huberPhi_eq_lin (le_of_lt h)]
    nlinarith

lemma huberPhi_max_formula (t a s : ℝ) (_ht : 0 ≤ t) (hs : |s| ≤ t) :
    2 * a * s - s ^ 2 ≤ huberPhi t a := by
  have h1 : 2 * a * s - s ^ 2 ≤ 2 * |a| * |s| - |s| ^ 2 := by
    rw [sq_abs]
    have : a * s ≤ |a| * |s| := by
      rw [← abs_mul]; exact le_abs_self _
    linarith
  by_cases h : |a| ≤ t
  · rw [huberPhi_eq_sq h]
    nlinarith [sq_abs a, sq_nonneg (|a| - |s|)]
  · push Not at h
    rw [huberPhi_eq_lin (le_of_lt h)]
    have hdiff : (2 * t * |a| - t ^ 2) - (2 * |a| * |s| - |s| ^ 2) =
        (t - |s|) * (2 * |a| - t - |s|) := by ring
    have hge : 0 ≤ (t - |s|) * (2 * |a| - t - |s|) := by
      apply mul_nonneg <;> linarith
    linarith

/-- Truncation `T_t(a) = max (-t) (min a t)`. -/
@[expose] def trunc (t a : ℝ) : ℝ := max (-t) (min a t)

lemma abs_trunc_le {t a : ℝ} (ht : 0 ≤ t) : |trunc t a| ≤ t := by
  unfold trunc
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

lemma huberPhi_attained {t a : ℝ} (ht : 0 ≤ t) :
    2 * a * trunc t a - (trunc t a) ^ 2 = huberPhi t a := by
  unfold trunc
  by_cases h1 : a ≤ -t
  · have hmin : min a t = a := min_eq_left (by linarith)
    rw [hmin, max_eq_left h1]
    have habs : |a| = -a := abs_of_nonpos (by linarith)
    rw [huberPhi_eq_lin (by linarith), habs]
    ring
  · push Not at h1
    by_cases h2 : a ≤ t
    · rw [min_eq_left h2, max_eq_right (le_of_lt h1)]
      rw [huberPhi_eq_sq (abs_le.mpr ⟨le_of_lt h1, h2⟩)]
      ring
    · push Not at h2
      rw [min_eq_right (le_of_lt h2), max_eq_right (by linarith)]
      have habs : |a| = a := abs_of_nonneg (by linarith)
      rw [huberPhi_eq_lin (by linarith), habs]
      ring

/-! ### Adjointness `⟨Du, p⟩ = ⟨u, D*p⟩` and Square-Face Identity Eq. (3.4) -/

/-- Sign helper `sgn false = -1`, `sgn true = 1`. -/
@[expose] def boolSgn (b : Bool) : ℝ :=
  match b with
  | true => 1
  | false => -1

lemma Dstar_eq_sgn {n : ℕ} (p : EdgeFn n) (x : Vertex n) :
    Dstar p x = ∑ i : Fin n, boolSgn (x i) * p i (Function.update x i false) := by
  unfold Dstar boolSgn
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i
  · simp [update_self_eq x i hx]
  · simp

lemma edgeIP_D_eq_vertIP_Dstar {n : ℕ} (u : Vertex n → ℝ) (p : EdgeFn n) :
    edgeIP (D u) p = vertIP u (Dstar p) := by
  unfold edgeIP edgeSum D vertIP Dstar
  have h1 : ∀ i : Fin n,
      (∑ x : Vertex n, match x i with
        | false => (u (Function.update x i true) - u (Function.update x i false)) * p i x
        | true => 0) =
      (∑ x : Vertex n, match x i with
        | true => u x * p i (Function.update x i false)
        | false => u x * (-p i x)) := by
    intro i
    have hsplit :
        (∑ x : Vertex n, match x i with
          | false => (u (Function.update x i true) - u (Function.update x i false)) * p i x
          | true => 0) =
        (∑ x : Vertex n, match x i with
          | false => u (Function.update x i true) * p i x
          | true => 0) +
        (∑ x : Vertex n, match x i with
          | false => u x * (-p i x)
          | true => 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      cases hx : x i
      · simp [update_self_eq x i hx]; ring
      · simp
    rw [hsplit]
    have hflip :
        (∑ x : Vertex n, match x i with
          | false => u (Function.update x i true) * p i x
          | true => 0) =
        (∑ y : Vertex n, match y i with
          | true => u y * p i (Function.update y i false)
          | false => 0) := by
      rw [← Equiv.sum_comp (flipCoordEquiv i)]
      apply Finset.sum_congr rfl
      intro x _
      simp only [flipCoordEquiv_apply, flipCoord_apply_same]
      cases hx : x i
      · simp
      · simp only [Bool.not_true]
        have hfx : flipCoord i x = Function.update x i false := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [flipCoord, hx]
          · simp [flipCoord, hji]
        have hupd : Function.update (flipCoord i x) i true = x := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [hx]
          · simp [flipCoord, hji]
        rw [hupd, hfx]
    rw [hflip, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    cases y i <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> rfl

/-- Face difference `α_F(p) = a_1 - a_0` for a 2D face `(i, j, z)` with `z i = false, z j = false`. -/
@[expose] def faceAlpha {n : ℕ} (i j : Fin n) (z : Vertex n) (p : EdgeFn n) : ℝ :=
  p i (Function.update z j true) - p i z

/-- Face difference `β_F(p) = b_1 - b_0` for a 2D face `(i, j, z)` with `z i = false, z j = false`. -/
@[expose] def faceBeta {n : ℕ} (i j : Fin n) (z : Vertex n) (p : EdgeFn n) : ℝ :=
  p j (Function.update z i true) - p j z

lemma sum_four_corners {n : ℕ} {i j : Fin n} (hij : i ≠ j) (g : Vertex n → ℝ) :
    (∑ x : Vertex n, g x) =
    ∑ z : Vertex n,
      match z i, z j with
      | false, false =>
          g z + g (Function.update z i true) + g (Function.update z j true) +
            g (Function.update (Function.update z i true) j true)
      | _, _ => 0 := by
  have hpart : ∀ x : Vertex n,
      g x =
      (match x i, x j with | false, false => g x | _, _ => 0) +
      (match x i, x j with | true, false => g x | _, _ => 0) +
      (match x i, x j with | false, true => g x | _, _ => 0) +
      (match x i, x j with | true, true => g x | _, _ => 0) := by
    intro x; cases x i <;> cases x j <;> simp
  conv_lhs => arg 2; ext x; rw [hpart x]
  simp only [Finset.sum_add_distrib]
  have htf :
      (∑ x : Vertex n, match x i, x j with | true, false => g x | _, _ => 0) =
      ∑ z : Vertex n, match z i, z j with | false, false => g (Function.update z i true) | _, _ => 0 := by
    rw [← Equiv.sum_comp (flipCoordEquiv i)]
    apply Finset.sum_congr rfl
    intro z _
    simp only [flipCoordEquiv_apply, flipCoord_apply_same, flipCoord_apply_ne hij.symm]
    cases hzi : z i <;> cases hzj : z j <;> simp
    have : flipCoord i z = Function.update z i true := by
      funext k; by_cases hk : k = i <;> simp [flipCoord, hk, hzi]
    rw [this]
  have hft :
      (∑ x : Vertex n, match x i, x j with | false, true => g x | _, _ => 0) =
      ∑ z : Vertex n, match z i, z j with | false, false => g (Function.update z j true) | _, _ => 0 := by
    rw [← Equiv.sum_comp (flipCoordEquiv j)]
    apply Finset.sum_congr rfl
    intro z _
    simp only [flipCoordEquiv_apply, flipCoord_apply_same, flipCoord_apply_ne hij]
    cases hzi : z i <;> cases hzj : z j <;> simp
    have : flipCoord j z = Function.update z j true := by
      funext k; by_cases hk : k = j <;> simp [flipCoord, hk, hzj]
    rw [this]
  have htt :
      (∑ x : Vertex n, match x i, x j with | true, true => g x | _, _ => 0) =
      ∑ z : Vertex n, match z i, z j with
        | false, false => g (Function.update (Function.update z i true) j true)
        | _, _ => 0 := by
    rw [← Equiv.sum_comp ((flipCoordEquiv i).trans (flipCoordEquiv j))]
    apply Finset.sum_congr rfl
    intro z _
    simp only [Equiv.trans_apply, flipCoordEquiv_apply, flipCoord_apply_same,
      flipCoord_apply_ne hij, flipCoord_apply_ne hij.symm]
    cases hzi : z i <;> cases hzj : z j <;> simp
    have : flipCoord j (flipCoord i z) = Function.update (Function.update z i true) j true := by
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [flipCoord, hzj, hij.symm]
      · by_cases hki : k = i
        · subst hki; simp [flipCoord, hzi, hij]
        · simp [flipCoord, hki, hkj]
    rw [this]
  rw [htf, hft, htt, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  cases z i <;> cases z j <;> simp

/-- **Equation (3.4) (`arXiv:2612.33646`)**: Exact square-face expansion of `(1/2) ‖D* p‖_2^2`. -/
lemma half_vertNormSq_Dstar {n : ℕ} (p : EdgeFn n) :
    (1 / 2 : ℝ) * vertNormSq (Dstar p) =
    edgeNormSq p +
    ∑ i : Fin n, ∑ j : Fin n,
      if i < j then
        ∑ z : Vertex n,
          match z i, z j with
          | false, false => faceAlpha i j z p * faceBeta i j z p
          | _, _ => 0
      else 0 := by
  have hexpand : vertNormSq (Dstar p) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ x : Vertex n,
        boolSgn (x i) * boolSgn (x j) *
          p i (Function.update x i false) * p j (Function.update x j false) := by
    unfold vertNormSq
    simp_rw [Dstar_eq_sgn, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hdiag : ∀ i : Fin n,
      (∑ x : Vertex n,
        boolSgn (x i) * boolSgn (x i) *
          p i (Function.update x i false) * p i (Function.update x i false)) =
      2 * (∑ x : Vertex n, match x i with | false => (p i x) ^ 2 | true => 0) := by
    intro i
    have hsplit : ∀ x : Vertex n,
        boolSgn (x i) * boolSgn (x i) *
          p i (Function.update x i false) * p i (Function.update x i false) =
        (match x i with | false => (p i x) ^ 2 | true => 0) +
        (match x i with | true => (p i (Function.update x i false)) ^ 2 | false => 0) := by
      intro x
      cases hx : x i
      · simp [boolSgn, update_self_eq x i hx, sq]
      · simp [boolSgn, sq]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hflip :
        (∑ x : Vertex n, match x i with | true => (p i (Function.update x i false)) ^ 2 | false => 0) =
        ∑ x : Vertex n, match x i with | false => (p i x) ^ 2 | true => 0 := by
      rw [← Equiv.sum_comp (flipCoordEquiv i)]
      apply Finset.sum_congr rfl
      intro x _
      simp only [flipCoordEquiv_apply, flipCoord_apply_same]
      cases hx : x i
      · simp only [Bool.not_false]
        have : Function.update (flipCoord i x) i false = x := by
          funext k; by_cases hk : k = i <;> simp [flipCoord, hk, hx]
        rw [this]
      · simp
    rw [hflip]; ring
  have hoff : ∀ i j : Fin n, i ≠ j →
      (∑ x : Vertex n,
        boolSgn (x i) * boolSgn (x j) *
          p i (Function.update x i false) * p j (Function.update x j false)) =
      ∑ z : Vertex n,
        match z i, z j with
        | false, false => faceAlpha i j z p * faceBeta i j z p
        | _, _ => 0 := by
    intro i j hij
    rw [sum_four_corners hij]
    apply Finset.sum_congr rfl
    intro z _
    cases hzi : z i <;> cases hzj : z j <;> simp only
    have hu1 : Function.update z i false = z := update_self_eq z i hzi
    have hu2 : Function.update z j false = z := update_self_eq z j hzj
    have hu3 : Function.update (Function.update z i true) i false = z := by
      funext k; by_cases hk : k = i <;> simp [hk, hzi]
    have hu4 : Function.update (Function.update z i true) j false = Function.update z i true := by
      funext k; by_cases hkj : k = j
      · subst hkj; simp [hij.symm, hzj]
      · simp [hkj]
    have hu5 : Function.update (Function.update z j true) i false = Function.update z j true := by
      funext k; by_cases hki : k = i
      · subst hki; simp [hij, hzi]
      · simp [hki]
    have hu6 : Function.update (Function.update z j true) j false = z := by
      funext k; by_cases hk : k = j <;> simp [hk, hzj]
    have hu7 : Function.update (Function.update (Function.update z i true) j true) i false =
        Function.update z j true := by
      funext k; by_cases hki : k = i
      · subst hki; simp [hij, hzi]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
    have hu8 : Function.update (Function.update (Function.update z i true) j true) j false =
        Function.update z i true := by
      funext k; by_cases hkj : k = j
      · subst hkj; simp [hij.symm, hzj]
      · simp [hkj]
    simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      hzi, hzj, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, boolSgn, faceAlpha, faceBeta]
    ring
  -- Now split `∑ i, ∑ j` into `i = j`, `i < j`, `j < i`.
  set F : Fin n → Fin n → ℝ := fun i j =>
    ∑ x : Vertex n, boolSgn (x i) * boolSgn (x j) *
      p i (Function.update x i false) * p j (Function.update x j false)
  have hFsymm : ∀ i j, F i j = F j i := by
    intro i j
    apply Finset.sum_congr rfl
    intro x _; ring
  have htrich : ∀ i j : Fin n,
      F i j = (if i = j then F i j else 0) + (if i < j then F i j else 0) +
        (if j < i then F i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt.mpr (le_of_lt h)]
    · subst h; simp
    · simp [h, ne_of_gt h, not_lt.mpr (le_of_lt h)]
  have hsplit_all : (∑ i : Fin n, ∑ j : Fin n, F i j) =
      (∑ i : Fin n, F i i) + 2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then F i j else 0) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, F i j) =
        (∑ i : Fin n, ∑ j : Fin n, if i = j then F i j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then F i j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i then F i j else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      exact htrich i j
    have hdiag_sum : (∑ i : Fin n, ∑ j : Fin n, if i = j then F i j else 0) =
        ∑ i : Fin n, F i i := by
      apply Finset.sum_congr rfl; intro i _
      simp
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then F i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then F i j else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hFsymm]
    linarith
  have hsum_diag : (∑ i : Fin n, F i i) = 2 * edgeNormSq p := by
    unfold edgeNormSq edgeSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact hdiag i
  have hsum_lt : (∑ i : Fin n, ∑ j : Fin n, if i < j then F i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          ∑ z : Vertex n,
            match z i, z j with
            | false, false => faceAlpha i j z p * faceBeta i j z p
            | _, _ => 0
        else 0 := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split_ifs with h
    · exact hoff i j (ne_of_lt h)
    · rfl
  change (1 / 2 : ℝ) * vertNormSq (Dstar p) = _
  rw [hexpand]
  change (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, F i j) = _
  rw [hsplit_all, hsum_diag, hsum_lt]
  have hhalf : ∀ A B : ℝ, (1 / 2 : ℝ) * (2 * A + 2 * B) = A + B := fun A B => by ring
  exact hhalf _ _

/-! ### Hyperoctahedral automorphisms and affine numberings -/

/-- Hyperoctahedral automorphism `(σ, c)` acting on `Q_n`: `x ↦ (fun i => bne (x (σ i)) (c i))`. -/
@[expose] def hyperAuto {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool) : Equiv.Perm (Vertex n) where
  toFun x := fun i => bne (x (σ i)) (c i)
  invFun y := fun j => bne (y (σ.symm j)) (c (σ.symm j))
  left_inv x := by
    funext j
    simp only [Equiv.apply_symm_apply]
    cases x j <;> cases c (σ.symm j) <;> rfl
  right_inv y := by
    funext i
    simp only [Equiv.symm_apply_apply]
    cases y i <;> cases c i <;> rfl

@[simp] lemma hyperAuto_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool)
    (x : Vertex n) (i : Fin n) :
    hyperAuto σ c x i = bne (x (σ i)) (c i) := by rfl

lemma edgeSum_symm_comp_hyperAuto {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool)
    (g : ℝ → ℝ) (hg : ∀ a, g (-a) = g a) (f : Vertex n → ℝ) :
    edgeSum (fun i x => g (f (hyperAuto σ c (Function.update x i true)) - f (hyperAuto σ c x))) =
    edgeSum (fun i x => g (f (Function.update x i true) - f x)) := by
  unfold edgeSum
  have hreidx_i :
      (∑ i : Fin n, ∑ x : Vertex n,
        match x i with
        | false => g (f (hyperAuto σ c (Function.update x i true)) - f (hyperAuto σ c x))
        | true => 0) =
      ∑ j : Fin n, ∑ x : Vertex n,
        match x (σ j) with
        | false => g (f (hyperAuto σ c (Function.update x (σ j) true)) - f (hyperAuto σ c x))
        | true => 0 := by
    exact (Equiv.sum_comp σ _).symm
  rw [hreidx_i]
  apply Finset.sum_congr rfl
  intro j _
  have hstep : ∀ x : Vertex n,
      hyperAuto σ c (Function.update x (σ j) true) =
      Function.update (hyperAuto σ c x) j (!(c j)) := by
    intro x
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [hyperAuto]
    · have hne : σ k ≠ σ j := fun h => hkj (σ.injective h)
      simp [hyperAuto, hkj, hne]
  cases hcj : c j
  · -- c j = false: `hyperAuto σ c` preserves bit `j` orientation
    symm
    rw [← Equiv.sum_comp (hyperAuto σ c)]
    apply Finset.sum_congr rfl
    intro x _
    have hyj : (hyperAuto σ c x) j = x (σ j) := by simp [hcj]
    rw [hyj, hstep x, hcj]
    cases x (σ j) <;> simp
  · -- c j = true: `hyperAuto σ c` reverses bit `j`, so compose with `flipCoordEquiv j`
    symm
    rw [← Equiv.sum_comp ((hyperAuto σ c).trans (flipCoordEquiv j))]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Equiv.trans_apply, flipCoordEquiv_apply, flipCoord_apply_same]
    have hyj : (hyperAuto σ c x) j = !(x (σ j)) := by simp [hcj]
    rw [hyj, Bool.not_not]
    cases hx : x (σ j)
    · simp only
      have hy_true : (hyperAuto σ c x) j = true := by rw [hyj, hx]; rfl
      have hfl : flipCoord j (hyperAuto σ c x) = Function.update (hyperAuto σ c x) j false := by
        funext k; by_cases hk : k = j <;> simp [flipCoord, hk, hy_true]
      have hfl_up : Function.update (flipCoord j (hyperAuto σ c x)) j true =
          hyperAuto σ c x := by
        funext k; by_cases hk : k = j <;> simp [flipCoord, hk, hy_true]
      rw [hstep x, hcj, Bool.not_true, hfl_up, hfl]
      have hneg : f (Function.update (hyperAuto σ c x) j false) - f (hyperAuto σ c x) =
          -(f (hyperAuto σ c x) - f (Function.update (hyperAuto σ c x) j false)) := by ring
      rw [hneg, hg]
    · simp

lemma E_r_hyperAuto_bin {n : ℕ} (r : ℝ) (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool)
    (f : Vertex n → ℝ)
    (hf : ∀ x, f x = ((∑ i : Fin n, (bne (x (σ i)) (c i)).toNat * 2 ^ (i : ℕ) : ℕ) : ℝ)) :
    E_r r f = E_r r (binVal (n := n)) := by
  have hfeq : f = fun x => binVal (hyperAuto σ c x) := by
    funext x; rw [hf x]; rfl
  subst hfeq
  exact edgeSum_symm_comp_hyperAuto σ c (fun a => |a| ^ r) (fun a => by rw [abs_neg]) (binVal (n := n))

lemma E2_hyperAuto_bin {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool)
    (f : Vertex n → ℝ)
    (hf : ∀ x, f x = ((∑ i : Fin n, (bne (x (σ i)) (c i)).toNat * 2 ^ (i : ℕ) : ℕ) : ℝ)) :
    E2 f = E2 (binVal (n := n)) := by
  have hfeq : f = fun x => binVal (hyperAuto σ c x) := by
    funext x; rw [hf x]; rfl
  subst hfeq
  exact edgeSum_symm_comp_hyperAuto σ c (fun a => a ^ 2) (fun a => by ring) (binVal (n := n))

/-- Every affine numbering `f : Vertex n ≃ Fin (2 ^ n)` is obtained from `bin` by permuting
and complementing coordinates. -/
lemma affine_numbering_eq_hyperAuto {n : ℕ} (f : Vertex n ≃ Fin (2 ^ n))
    (haff : IsAffine (fun x => ((f x : ℕ) : ℝ))) :
    ∃ (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool), ∀ x : Vertex n,
      (f x : ℕ) = ∑ i : Fin n, (bne (x (σ i)) (c i)).toNat * 2 ^ (i : ℕ) := by
  rcases haff with ⟨c₀, a, ha⟩
  -- Step 1: complement coordinates where a i < 0 so all weights become ≥ 0.
  let d : Fin n → Bool := fun i => decide (a i < 0)
  let g : Vertex n ≃ Fin (2 ^ n) := (hyperAuto (Equiv.refl (Fin n)) d).trans f
  let a' : Fin n → ℝ := fun i => |a i|
  let c₁ : ℝ := c₀ + ∑ i : Fin n, if a i < 0 then a i else 0
  have hg_aff : ∀ x : Vertex n, ((g x : ℕ) : ℝ) = c₁ + ∑ i : Fin n, a' i * ((x i).toNat : ℝ) := by
    intro x
    change ((f (hyperAuto (Equiv.refl (Fin n)) d x) : ℕ) : ℝ) = _
    dsimp only at ha
    rw [ha]
    dsimp only [c₁, a']
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hyperAuto_apply, Equiv.refl_apply]
    cases hdi : d i
    · have hai : ¬ a i < 0 := of_decide_eq_false hdi
      simp only [hai, ↓reduceIte, abs_of_nonneg (not_lt.mp hai)]
      cases x i <;> simp
    · have hai : a i < 0 := of_decide_eq_true hdi
      simp only [hai, ↓reduceIte, abs_of_neg hai]
      cases x i <;> simp
  -- Step 2: sort `a'` in ascending order via `Tuple.sort a'`.
  let τ : Equiv.Perm (Fin n) := Tuple.sort a'
  let h : Vertex n ≃ Fin (2 ^ n) := (hyperAuto τ.symm (fun _ => false)).trans g
  let b : Fin n → ℝ := a' ∘ τ
  have hb_mono : Monotone b := Tuple.monotone_sort a'
  have hh_aff : ∀ x : Vertex n, ((h x : ℕ) : ℝ) = c₁ + ∑ i : Fin n, b i * ((x i).toNat : ℝ) := by
    intro x
    change ((g (hyperAuto τ.symm (fun _ => false) x) : ℕ) : ℝ) = _
    rw [hg_aff]
    congr 1
    refine (Equiv.sum_comp τ (fun i => a' i * (((hyperAuto τ.symm (fun _ => false) x) i).toNat : ℝ))).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    simp [hyperAuto, b]
  -- Step 3: show `c₁ = 0` and `b i` is a strictly increasing sequence of positive integers.
  have hb_nonneg : ∀ i, 0 ≤ b i := fun i => abs_nonneg _
  have hc1_zero : c₁ = 0 := by
    obtain ⟨x0, hx0⟩ := h.surjective ⟨0, by positivity⟩
    have h0_le : c₁ ≤ ((h x0 : ℕ) : ℝ) := by
      rw [hh_aff x0]
      have : 0 ≤ ∑ i : Fin n, b i * ((x0 i).toNat : ℝ) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hb_nonneg i) (Nat.cast_nonneg _))
      linarith
    have h0_ge : 0 ≤ c₁ := by
      have := hh_aff (fun _ => false)
      simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero] at this
      linarith [Nat.cast_nonneg (α := ℝ) (h (fun _ => false) : ℕ)]
    have hx0_val : ((h x0 : ℕ) : ℝ) = 0 := by rw [hx0]; simp
    linarith
  have hh_nat : ∀ x : Vertex n, ((h x : ℕ) : ℝ) = ∑ i : Fin n, b i * ((x i).toNat : ℝ) := by
    intro x; rw [hh_aff x, hc1_zero, zero_add]
  let bN : Fin n → ℕ := fun i => (h (Function.update (fun _ => false) i true) : ℕ)
  have hb_eq_bN : ∀ i : Fin n, b i = (bN i : ℝ) := by
    intro i
    have hi := hh_nat (Function.update (fun _ => false) i true)
    have hsum : (∑ j : Fin n, b j * ((Function.update (fun _ => false) i true j).toNat : ℝ)) = b i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hni; exact (hni (Finset.mem_univ i)).elim
    linarith
  have hh_sum : ∀ x : Vertex n, (h x : ℕ) = ∑ i : Fin n, (x i).toNat * bN i := by
    intro x
    have hr : ((h x : ℕ) : ℝ) = ((∑ i : Fin n, (x i).toNat * bN i : ℕ) : ℝ) := by
      rw [hh_nat x]
      push_cast
      apply Finset.sum_congr rfl
      intro i _; rw [hb_eq_bN i]; ring
    exact_mod_cast hr
  have hbN_pos : ∀ i : Fin n, 0 < bN i := by
    intro i
    by_contra h0
    have hzero : bN i = 0 := by omega
    have heq : h (Function.update (fun _ => false) i true) = h (fun _ => false) := by
      apply Fin.ext
      have h1 : (h (fun _ => false) : ℕ) = 0 := by rw [hh_sum]; simp
      change bN i = (h (fun _ => false) : ℕ)
      omega
    have hneq : Function.update (fun _ => false) i true ≠ (fun _ => false) := by
      intro he
      have := congrFun he i
      simp at this
    exact hneq (h.injective heq)
  have hbN_mono : Monotone bN := by
    intro i j hij
    have : (bN i : ℝ) ≤ (bN j : ℝ) := by rw [← hb_eq_bN i, ← hb_eq_bN j]; exact hb_mono hij
    exact_mod_cast this
  -- Step 4: strong induction proving `bN j = 2 ^ j` for all `j : Fin n`.
  have hbN_pow : ∀ k : ℕ, ∀ hk : k < n, bN ⟨k, hk⟩ = 2 ^ k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      -- Every m < 2^k is realized as `h y` with `y` supported on `< k`.
      have hreal : ∀ m < 2 ^ k, ∃ y : Vertex n, (∀ j : Fin n, k ≤ (j : ℕ) → y j = false) ∧
          (h y : ℕ) = m := by
        intro m hm
        refine ⟨fun j => if (j : ℕ) < k then m.testBit (j : ℕ) else false, ?_, ?_⟩
        · intro j hj; simp [not_lt.mpr hj]
        · rw [hh_sum]
          have hsub : (∑ j : Fin n, (if (j : ℕ) < k then m.testBit (j : ℕ) else false).toNat * bN j) =
              ∑ j : Fin k, (m.testBit (j : ℕ)).toNat * 2 ^ (j : ℕ) := by
            have h1 : (∑ j : Fin n, (if (j : ℕ) < k then m.testBit (j : ℕ) else false).toNat * bN j) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k),
                  (m.testBit (j : ℕ)).toNat * bN j := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro j _
              split_ifs with hlt <;> simp
            rw [h1]
            refine Finset.sum_bij (fun j _ => ⟨(j : ℕ), by
                have := (Finset.mem_filter.mp ‹_›).2; exact this⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
              (fun j _ => ⟨⟨j.1, lt_trans j.isLt hk⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
              (fun j hj => ?_)
            have hjk : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
            rw [ih j.1 hjk (lt_trans hjk hk)]
          rw [hsub]
          exact binNat_of_testBit k ⟨m, hm⟩
      have hge : 2 ^ k ≤ bN ⟨k, hk⟩ := by
        by_contra hlt
        push Not at hlt
        obtain ⟨y, hy_supp, hy_val⟩ := hreal (bN ⟨k, hk⟩) hlt
        have heq : h y = h (Function.update (fun _ => false) ⟨k, hk⟩ true) := Fin.ext hy_val
        have hy_eq := h.injective heq
        have hfalse := hy_supp ⟨k, hk⟩ (le_refl k)
        have htrue : y ⟨k, hk⟩ = true := by rw [hy_eq]; simp
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
      have hle : bN ⟨k, hk⟩ ≤ 2 ^ k := by
        by_contra hgt
        push Not at hgt
        have hpow_lt : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hk
        obtain ⟨x, hx⟩ := h.surjective ⟨2 ^ k, hpow_lt⟩
        by_cases hall : ∀ j : Fin n, k ≤ (j : ℕ) → x j = false
        · -- Then `h x < 2 ^ k`, contradicting `h x = 2 ^ k`.
          have hval : (h x : ℕ) < 2 ^ k := by
            rw [hh_sum]
            have hsub : (∑ j : Fin n, (x j).toNat * bN j) =
                binNat (fun j : Fin k => x ⟨j.1, lt_trans j.isLt hk⟩) := by
              unfold binNat
              have h1 : (∑ j : Fin n, (x j).toNat * bN j) =
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k),
                    (x j).toNat * bN j := by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro j _
                split_ifs with hlt
                · rfl
                · rw [hall j (not_lt.mp hlt)]; simp
              rw [h1]
              refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
                (fun j _ => ⟨⟨j.1, lt_trans j.isLt hk⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
                (fun j hj => ?_)
              have hjk : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
              rw [ih j.1 hjk (lt_trans hjk hk)]
            rw [hsub]
            exact binNat_lt _
          have : (h x : ℕ) = 2 ^ k := congrArg Fin.val hx
          omega
        · push Not at hall
          obtain ⟨j, hkj, hxj⟩ := hall
          have hxj_t : x j = true := by cases h : x j <;> simp_all
          have hge_bj : bN j ≤ (h x : ℕ) := by
            rw [hh_sum]
            have hterm : bN j = (x j).toNat * bN j := by simp [hxj_t]
            rw [hterm]
            exact Finset.single_le_sum (f := fun i => (x i).toNat * bN i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have hbk_le_bj : bN ⟨k, hk⟩ ≤ bN j := hbN_mono (Fin.mk_le_mk.mpr hkj)
          have hx_val : (h x : ℕ) = 2 ^ k := congrArg Fin.val hx
          omega
      omega
  -- Step 5: recover `f` in terms of `σ = τ` and `c = fun i => d (τ i)`.
  refine ⟨τ, fun i => d (τ i), fun x => ?_⟩
  have hx_eq : f x = h (hyperAuto τ (fun i => d (τ i)) x) := by
    change f x = f (hyperAuto (Equiv.refl (Fin n)) d
      (hyperAuto τ.symm (fun _ => false) (hyperAuto τ (fun i => d (τ i)) x)))
    congr 1
    funext j
    simp only [hyperAuto_apply, Equiv.refl_apply, Equiv.apply_symm_apply]
    cases x j <;> cases d j <;> rfl
  rw [hx_eq, hh_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hbN_pow i.1 i.isLt]
  rfl

end HarperCoding
