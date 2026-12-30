module

public import HarperCoding.Hypercube
public import HarperCoding.EdgeIsoperimetry
public import Mathlib.Topology.Order.Compact

public section

namespace HarperCoding

noncomputable section

/-- Canonical edge box `K_t = {p ∈ ℝ^E : ∀ i x, x i = false → |p i x| ≤ t, x i = true → p i x = 0}`. -/
@[expose] def K_box {n : ℕ} (t : ℝ) : Set (EdgeFn n) :=
  {p : EdgeFn n | ∀ (i : Fin n) (x : Vertex n),
    match x i with
    | false => p i x ∈ Set.Icc (-t) t
    | true => p i x = 0}

lemma mem_K_box_iff {n : ℕ} {t : ℝ} {p : EdgeFn n} :
    p ∈ K_box t ↔ ∀ (i : Fin n) (x : Vertex n),
      match x i with
      | false => |p i x| ≤ t
      | true => p i x = 0 := by
  constructor <;> intro h i x <;> have hi := h i x <;> cases hx : x i <;> simp only [hx] at hi ⊢
  · exact abs_le.mpr hi
  · exact hi
  · exact abs_le.mp hi
  · exact hi

lemma K_box_nonempty {n : ℕ} {t : ℝ} (ht : 0 ≤ t) : (K_box (n := n) t).Nonempty := by
  refine ⟨fun _ _ => 0, fun i x => ?_⟩
  cases x i
  · exact ⟨by linarith, ht⟩
  · rfl

lemma isCompact_K_box {n : ℕ} (t : ℝ) : IsCompact (K_box (n := n) t) := by
  have heq : K_box (n := n) t =
      Set.pi Set.univ (fun i : Fin n =>
        Set.pi Set.univ (fun x : Vertex n =>
          match x i with
          | false => Set.Icc (-t) t
          | true => ({0} : Set ℝ))) := by
    ext p
    simp only [K_box, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor <;> intro h i x <;> have hi := h i x <;> cases hx : x i <;> simp_all
  rw [heq]
  refine isCompact_univ_pi (fun i => isCompact_univ_pi (fun x => ?_))
  cases x i
  · exact isCompact_Icc
  · exact isCompact_singleton

lemma continuous_eval_edge {n : ℕ} (i : Fin n) (x : Vertex n) :
    Continuous (fun p : EdgeFn n => p i x) :=
  (continuous_apply x).comp (continuous_apply i)

lemma continuous_edgeSum {n : ℕ} (F : Fin n → Vertex n → EdgeFn n → ℝ)
    (hF : ∀ i x, Continuous (F i x)) :
    Continuous (fun p : EdgeFn n => edgeSum (fun i x => F i x p)) := by
  unfold edgeSum
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun x _ => ?_))
  cases x i
  · exact hF i x
  · exact continuous_const

lemma continuous_Dstar_at {n : ℕ} (x : Vertex n) :
    Continuous (fun p : EdgeFn n => Dstar p x) := by
  unfold Dstar
  refine continuous_finsetSum _ (fun i _ => ?_)
  cases x i
  · exact (continuous_eval_edge i x).neg
  · exact continuous_eval_edge i (Function.update x i false)

lemma continuous_vertNormSq_Dstar {n : ℕ} :
    Continuous (fun p : EdgeFn n => vertNormSq (Dstar p)) := by
  unfold vertNormSq
  exact continuous_finsetSum _ (fun x _ => (continuous_Dstar_at x).pow 2)

lemma continuous_edgeNormSq {n : ℕ} :
    Continuous (fun p : EdgeFn n => edgeNormSq p) :=
  continuous_edgeSum (fun i x p => (p i x) ^ 2) (fun i x => (continuous_eval_edge i x).pow 2)

/-- Dual objective `2 ⟨Df, q⟩ - (1/2) ‖D* q‖_2^2` for `V_t(f)`. -/
@[expose] def dualVObj {n : ℕ} (f : Vertex n → ℝ) (q : EdgeFn n) : ℝ :=
  2 * edgeIP (D f) q - (1 / 2 : ℝ) * vertNormSq (Dstar q)

lemma continuous_dualVObj {n : ℕ} (f : Vertex n → ℝ) :
    Continuous (dualVObj f) := by
  unfold dualVObj edgeIP
  have h1 : Continuous (fun q : EdgeFn n => edgeSum (fun i x => D f i x * q i x)) :=
    continuous_edgeSum (fun i x q => D f i x * q i x)
      (fun i x => continuous_const.mul (continuous_eval_edge i x))
  exact (continuous_const.mul h1).sub (continuous_const.mul continuous_vertNormSq_Dstar)

/-! ### Duality formulas Eq. (3.1) -/

lemma dualH_le_H_t {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (f : Vertex n → ℝ) (p : EdgeFn n)
    (hp : ∀ (i : Fin n) (x : Vertex n), x i = false → |p i x| ≤ t) :
    2 * edgeIP (D f) p - edgeNormSq p ≤ H_t t f := by
  unfold edgeIP edgeNormSq H_t edgeSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  cases hx : x i
  · simp only
    have hD : D f i x = f (Function.update x i true) - f x := by
      unfold D; rw [update_self_eq x i hx]
    rw [hD]
    have hle := huberPhi_max_formula t (f (Function.update x i true) - f x) (p i x) ht (hp i x hx)
    linarith
  · simp

lemma edgeIP_D_le_mul_E1 {n : ℕ} (t : ℝ) (_ht : 0 ≤ t) (h : Vertex n → ℝ) (q : EdgeFn n)
    (hq : ∀ (i : Fin n) (x : Vertex n), x i = false → |q i x| ≤ t) :
    edgeIP (D h) q ≤ t * E1 h := by
  unfold edgeIP E1 edgeSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  cases hx : x i
  · simp only
    have hD : D h i x = h (Function.update x i true) - h x := by
      unfold D; rw [update_self_eq x i hx]
    rw [hD]
    calc (h (Function.update x i true) - h x) * q i x
        ≤ |(h (Function.update x i true) - h x) * q i x| := le_abs_self _
      _ = |h (Function.update x i true) - h x| * |q i x| := abs_mul _ _
      _ ≤ |h (Function.update x i true) - h x| * t :=
          mul_le_mul_of_nonneg_left (hq i x hx) (abs_nonneg _)
      _ = t * |h (Function.update x i true) - h x| := mul_comm _ _
  · simp

/-- Exact algebraic identity Eq. (3.2). -/
lemma dualV_identity {n : ℕ} (f h : Vertex n → ℝ) (q : EdgeFn n) :
    2 * vertNormSq (fun x => f x - h x) + 2 * vertIP h (Dstar q) =
    dualVObj f q + 2 * vertNormSq (fun x => h x - f x + (1 / 2 : ℝ) * Dstar q x) := by
  unfold dualVObj
  rw [edgeIP_D_eq_vertIP_Dstar]
  unfold vertNormSq vertIP
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma dualVObj_le_V_t {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (f : Vertex n → ℝ) (q : EdgeFn n)
    (hq : ∀ (i : Fin n) (x : Vertex n), x i = false → |q i x| ≤ t) :
    dualVObj f q ≤ V_t t f := by
  unfold V_t
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨h, rfl⟩
  have hid := dualV_identity f h q
  have h1 : vertIP h (Dstar q) ≤ t * E1 h := by
    rw [← edgeIP_D_eq_vertIP_Dstar]
    exact edgeIP_D_le_mul_E1 t ht h q hq
  have h2 : 0 ≤ vertNormSq (fun x => h x - f x + (1 / 2 : ℝ) * Dstar q x) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold V_obj
  linarith

lemma Dstar_add {n : ℕ} (p q : EdgeFn n) (x : Vertex n) :
    Dstar (fun i y => p i y + q i y) x = Dstar p x + Dstar q x := by
  unfold Dstar
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> [ring; rfl]

lemma Dstar_smul {n : ℕ} (c : ℝ) (p : EdgeFn n) (x : Vertex n) :
    Dstar (fun i y => c * p i y) x = c * Dstar p x := by
  unfold Dstar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> [ring; rfl]

lemma Dstar_sub {n : ℕ} (p q : EdgeFn n) (x : Vertex n) :
    Dstar (fun i y => p i y - q i y) x = Dstar p x - Dstar q x := by
  unfold Dstar
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> [ring; rfl]

/-- **Duality Eq. (3.1) for `V_t`**: there exists `q ∈ K_box t` attaining `V_t(f) = dualVObj f q`. -/
theorem exists_max_dualVObj_eq_V_t {n : ℕ} (t : ℝ) (ht : 0 < t) (f : Vertex n → ℝ) :
    ∃ q ∈ K_box t, V_t t f = dualVObj f q := by
  obtain ⟨q, hq_mem, hq_max⟩ :=
    (isCompact_K_box (n := n) t).exists_isMaxOn (K_box_nonempty (le_of_lt ht))
      (continuous_dualVObj f).continuousOn
  refine ⟨q, hq_mem, ?_⟩
  have hq_abs : ∀ (i : Fin n) (x : Vertex n), x i = false → |q i x| ≤ t := by
    intro i x hx
    have := (mem_K_box_iff.mp hq_mem) i x
    simpa [hx] using this
  have hle : dualVObj f q ≤ V_t t f := dualVObj_le_V_t t (le_of_lt ht) f q hq_abs
  -- Set `h = f - (1/2) D* q` and show `⟨Dh, q⟩ = t E_1(h)`.
  let h : Vertex n → ℝ := fun x => f x - (1 / 2 : ℝ) * Dstar q x
  let v : EdgeFn n := fun i x =>
    match x i with
    | false => if 0 ≤ D h i x then t else -t
    | true => 0
  have hv_mem : v ∈ K_box t := by
    rw [mem_K_box_iff]
    intro i x
    cases hx : x i
    · dsimp only [v]
      simp only [hx]
      split_ifs <;> simp [abs_of_pos ht]
    · dsimp only [v]
      simp only [hx]
  have hv_eq : edgeIP (D h) v = t * E1 h := by
    unfold edgeIP E1 edgeSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    cases hx : x i
    · dsimp only [v]
      simp only [hx]
      have hD : D h i x = h (Function.update x i true) - h x := by
        unfold D; rw [update_self_eq x i hx]
      rw [hD]
      split_ifs with hnn
      · rw [abs_of_nonneg hnn]; ring
      · rw [abs_of_neg (lt_of_not_ge hnn)]; ring
    · simp
  have htight : edgeIP (D h) q = t * E1 h := by
    have hupper : edgeIP (D h) q ≤ t * E1 h := edgeIP_D_le_mul_E1 t (le_of_lt ht) h q hq_abs
    by_contra hne
    set δ : ℝ := t * E1 h - edgeIP (D h) q
    have hδ : 0 < δ := by
      have : edgeIP (D h) q < t * E1 h := lt_of_le_of_ne hupper hne
      dsimp only [δ]; linarith
    set C : ℝ := vertNormSq (Dstar (fun i x => v i x - q i x))
    have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    set lam : ℝ := min 1 (δ / (C + 1))
    have hlam_pos : 0 < lam := lt_min zero_lt_one (div_pos hδ (by linarith))
    have hlam_le1 : lam ≤ 1 := min_le_left _ _
    have hlam_le : lam ≤ δ / (C + 1) := min_le_right _ _
    let qlam : EdgeFn n := fun i x => (1 - lam) * q i x + lam * v i x
    have hqlam_mem : qlam ∈ K_box t := by
      rw [mem_K_box_iff]
      intro i x
      have hqi := (mem_K_box_iff.mp hq_mem) i x
      have hvi := (mem_K_box_iff.mp hv_mem) i x
      cases hx : x i
      · simp only [hx] at hqi hvi ⊢
        dsimp only [qlam]
        calc |(1 - lam) * q i x + lam * v i x|
            ≤ |(1 - lam) * q i x| + |lam * v i x| := abs_add_le _ _
          _ = (1 - lam) * |q i x| + lam * |v i x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (le_of_lt hlam_pos)]
          _ ≤ (1 - lam) * t + lam * t := by nlinarith
          _ = t := by ring
      · simp only [hx] at hqi hvi ⊢
        dsimp only [qlam]
        rw [hqi, hvi]; ring
    have hmax : dualVObj f qlam ≤ dualVObj f q := hq_max hqlam_mem
    have hid_q := dualV_identity f h q
    have hid_qlam := dualV_identity f h qlam
    have hzero : vertNormSq (fun x => h x - f x + (1 / 2 : ℝ) * Dstar q x) = 0 := by
      unfold vertNormSq
      apply Finset.sum_eq_zero
      intro x _; dsimp only [h]; ring
    have hdiff_star : ∀ x : Vertex n,
        Dstar qlam x - Dstar q x = lam * Dstar (fun i y => v i y - q i y) x := by
      intro x
      have h1 : Dstar qlam x = (1 - lam) * Dstar q x + lam * Dstar v x := by
        dsimp only [qlam]
        rw [Dstar_add, Dstar_smul, Dstar_smul]
      rw [h1, Dstar_sub]
      ring
    have hrem : vertNormSq (fun x => h x - f x + (1 / 2 : ℝ) * Dstar qlam x) =
        (1 / 4 : ℝ) * lam ^ 2 * C := by
      dsimp only [C]
      unfold vertNormSq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have heq : h x - f x + (1 / 2 : ℝ) * Dstar qlam x =
          (1 / 2 : ℝ) * (Dstar qlam x - Dstar q x) := by dsimp only [h]; ring
      dsimp only
      rw [heq, hdiff_star x]
      ring
    have hsub_ip : vertIP h (Dstar qlam) - vertIP h (Dstar q) = lam * δ := by
      have hlin : vertIP h (Dstar qlam) - vertIP h (Dstar q) =
          lam * (vertIP h (Dstar v) - vertIP h (Dstar q)) := by
        unfold vertIP
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        have h1 : Dstar qlam x - Dstar q x = lam * (Dstar v x - Dstar q x) := by
          rw [hdiff_star x, Dstar_sub]
        calc h x * Dstar qlam x - h x * Dstar q x
            = h x * (Dstar qlam x - Dstar q x) := by ring
          _ = h x * (lam * (Dstar v x - Dstar q x)) := by rw [h1]
          _ = lam * (h x * Dstar v x - h x * Dstar q x) := by ring
      rw [hlin, ← edgeIP_D_eq_vertIP_Dstar, ← edgeIP_D_eq_vertIP_Dstar, hv_eq]
    have hineq : 2 * (lam * δ) ≤ (1 / 2 : ℝ) * lam ^ 2 * C := by
      linarith
    have hdiv : 2 * δ ≤ (1 / 2 : ℝ) * lam * C := by
      nlinarith
    have hlamC : lam * C < δ := by
      have h1 : lam * C ≤ (δ / (C + 1)) * C := mul_le_mul_of_nonneg_right hlam_le hC
      have h2 : (δ / (C + 1)) * C < δ := by
        have hposC : 0 < C + 1 := by linarith
        rw [div_mul_eq_mul_div, div_lt_iff₀ hposC]
        nlinarith
      linarith
    linarith
  -- Now `V_obj t f h = dualVObj f q`, so `V_t t f ≤ dualVObj f q`.
  have hobj : V_obj t f h = dualVObj f q := by
    have hid := dualV_identity f h q
    have hzero : vertNormSq (fun x => h x - f x + (1 / 2 : ℝ) * Dstar q x) = 0 := by
      unfold vertNormSq; apply Finset.sum_eq_zero; intro x _; dsimp only [h]; ring
    have hip : vertIP h (Dstar q) = t * E1 h := by
      rw [← edgeIP_D_eq_vertIP_Dstar]; exact htight
    unfold V_obj
    linarith
  have hge : V_t t f ≤ dualVObj f q := by
    rw [← hobj]
    exact csInf_le (V_obj_bddBelow t (le_of_lt ht) f) ⟨h, rfl⟩
  linarith

/-! ### Lemma 3.1: Cycle-space projection bound -/

/-- Single 2D-face cycle perturbation `Δ ∈ ker D*` supported on the 4 edges of face `(i, j, z)`. -/
@[expose] def facePerturb {n : ℕ} (i j : Fin n) (z : Vertex n) (s : ℝ) : EdgeFn n :=
  fun k y =>
    if k = i ∧ y = z then s
    else if k = i ∧ y = Function.update z j true then -s
    else if k = j ∧ y = z then -s
    else if k = j ∧ y = Function.update z i true then s
    else 0

lemma Dstar_facePerturb {n : ℕ} {i j : Fin n} (hij : i ≠ j) {z : Vertex n}
    (hzi : z i = false) (hzj : z j = false) (s : ℝ) (x : Vertex n) :
    Dstar (facePerturb i j z s) x = 0 := by
  rw [Dstar_eq_sgn]
  have hsupp : ∀ k : Fin n, k ≠ i → k ≠ j →
      boolSgn (x k) * facePerturb i j z s k (Function.update x k false) = 0 := by
    intro k hki hkj
    simp [facePerturb, hki, hkj]
  have hsum : (∑ k : Fin n, boolSgn (x k) * facePerturb i j z s k (Function.update x k false)) =
      boolSgn (x i) * facePerturb i j z s i (Function.update x i false) +
      boolSgn (x j) * facePerturb i j z s j (Function.update x j false) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : (∑ k ∈ (Finset.univ.erase i).erase j,
        boolSgn (x k) * facePerturb i j z s k (Function.update x k false)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      exact hsupp k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk)
    rw [hrest, add_zero]
  rw [hsum]
  have hneq1 : z ≠ Function.update z j true := by
    intro h; have := congrFun h j; simp [hzj] at this
  have hneq2 : z ≠ Function.update z i true := by
    intro h; have := congrFun h i; simp [hzi] at this
  by_cases hother : ∀ k : Fin n, k ≠ i → k ≠ j → x k = z k
  · -- x agrees with z off {i, j}; check all 4 combinations of (x i, x j).
    have hupd_i : Function.update x i false =
        match x j with | false => z | true => Function.update z j true := by
      cases hxj : x j <;> funext k <;> by_cases hki : k = i
      · subst hki; simp [hzi]
      · by_cases hkj : k = j
        · subst hkj; simp [hki, hxj, hzj]
        · simp [hki, hother k hki hkj]
      · subst hki; simp [hzi, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hki, hxj]
        · simp [hki, hkj, hother k hki hkj]
    have hupd_j : Function.update x j false =
        match x i with | false => z | true => Function.update z i true := by
      cases hxi : x i <;> funext k <;> by_cases hkj : k = j
      · subst hkj; simp [hzj]
      · by_cases hki : k = i
        · subst hki; simp [hkj, hxi, hzi]
        · simp [hkj, hother k hki hkj]
      · subst hkj; simp [hzj, hij.symm]
      · by_cases hki : k = i
        · subst hki; simp [hkj, hxi]
        · simp [hki, hkj, hother k hki hkj]
    rw [hupd_i, hupd_j]
    cases x i <;> cases x j <;>
      simp [boolSgn, facePerturb, hij.symm, hneq1, hneq1.symm, hneq2.symm]
  · push Not at hother
    obtain ⟨k, hki, hkj, hxk⟩ := hother
    have hne_i1 : Function.update x i false ≠ z := by
      intro h; exact hxk (by have := congrFun h k; simpa [hki] using this)
    have hne_i2 : Function.update x i false ≠ Function.update z j true := by
      intro h; exact hxk (by have := congrFun h k; simpa [hki, hkj] using this)
    have hne_j1 : Function.update x j false ≠ z := by
      intro h; exact hxk (by have := congrFun h k; simpa [hkj] using this)
    have hne_j2 : Function.update x j false ≠ Function.update z i true := by
      intro h; exact hxk (by have := congrFun h k; simpa [hki, hkj] using this)
    simp [facePerturb, hij, hij.symm, hne_i1, hne_i2, hne_j1, hne_j2]

lemma edgeNormSq_add_facePerturb {n : ℕ} {i j : Fin n} (hij : i ≠ j) {z : Vertex n}
    (hzi : z i = false) (hzj : z j = false) (p : EdgeFn n) (s : ℝ) :
    edgeNormSq (fun k y => p k y + facePerturb i j z s k y) - edgeNormSq p =
    2 * s * (-faceAlpha i j z p + faceBeta i j z p + 2 * s) := by
  unfold edgeNormSq edgeSum
  rw [← Finset.sum_sub_distrib]
  have hneq1 : z ≠ Function.update z j true := by
    intro h; have := congrFun h j; simp [hzj] at this
  have hneq2 : z ≠ Function.update z i true := by
    intro h; have := congrFun h i; simp [hzi] at this
  have hdir : ∀ k : Fin n,
      (∑ x : Vertex n, match x k with
        | false => (p k x + facePerturb i j z s k x) ^ 2 | true => 0) -
      (∑ x : Vertex n, match x k with | false => (p k x) ^ 2 | true => 0) =
      if k = i then
        ((p i z + s) ^ 2 - (p i z) ^ 2) +
        ((p i (Function.update z j true) - s) ^ 2 - (p i (Function.update z j true)) ^ 2)
      else if k = j then
        ((p j z - s) ^ 2 - (p j z) ^ 2) +
        ((p j (Function.update z i true) + s) ^ 2 - (p j (Function.update z i true)) ^ 2)
      else 0 := by
    intro k
    rw [← Finset.sum_sub_distrib]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hneq1.symm, Finset.mem_univ _⟩)]
      have hrest : (∑ x ∈ (Finset.univ.erase z).erase (Function.update z j true),
          ((match x k with | false => (p k x + facePerturb k j z s k x) ^ 2 | true => 0) -
           (match x k with | false => (p k x) ^ 2 | true => 0))) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hx1 : x ≠ z := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        have hx2 : x ≠ Function.update z j true := Finset.ne_of_mem_erase hx
        cases x k <;> simp [facePerturb, hij, hx1, hx2]
      rw [hrest, add_zero]
      have hzj_i : Function.update z j true k = false := by simp [hij, hzi]
      simp only [hzi, hzj_i, facePerturb, hneq1.symm, and_self, and_false, ↓reduceIte]
      ring
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hneq2.symm, Finset.mem_univ _⟩)]
        have hrest : (∑ x ∈ (Finset.univ.erase z).erase (Function.update z i true),
            ((match x k with | false => (p k x + facePerturb i k z s k x) ^ 2 | true => 0) -
             (match x k with | false => (p k x) ^ 2 | true => 0))) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hx1 : x ≠ z := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          have hx2 : x ≠ Function.update z i true := Finset.ne_of_mem_erase hx
          cases x k <;> simp [facePerturb, hki, hx1, hx2]
        rw [hrest, add_zero]
        have hzi_j : Function.update z i true k = false := by simp [hki, hzj]
        simp only [hzj, hzi_j, facePerturb, hki, hneq2.symm, and_self, and_false, false_and, and_true, ↓reduceIte]
        ring
      · simp only [hki, hkj, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro x _
        cases x k <;> simp [facePerturb, hki, hkj]
  dsimp only
  refine (Finset.sum_congr rfl fun k _ => hdir k).trans ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : (∑ k ∈ (Finset.univ.erase i).erase j,
      if k = i then
        ((p i z + s) ^ 2 - (p i z) ^ 2) +
        ((p i (Function.update z j true) - s) ^ 2 - (p i (Function.update z j true)) ^ 2)
      else if k = j then
        ((p j z - s) ^ 2 - (p j z) ^ 2) +
        ((p j (Function.update z i true) + s) ^ 2 - (p j (Function.update z i true)) ^ 2)
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    simp [hki, hkj]
  rw [hrest, add_zero]
  simp only [hij.symm, ↓reduceIte, faceAlpha, faceBeta]
  ring

/-- **Lemma 3.1 (`arXiv:2612.33646`)**: Given `q ∈ ℝ^E` and `t ≥ ‖q‖_∞`, there exists
`p ∈ K_box t` with `D* p = D* q` and `2 ‖p‖_2^2 ≤ ‖D* q‖_2^2`. -/
theorem cycle_space_projection_box {n : ℕ} (q : EdgeFn n) (t : ℝ) (_ht : 0 ≤ t)
    (hq : ∀ (i : Fin n) (x : Vertex n), x i = false → |q i x| ≤ t) :
    ∃ p ∈ K_box t, (∀ x : Vertex n, Dstar p x = Dstar q x) ∧
      2 * edgeNormSq p ≤ vertNormSq (Dstar q) := by
  let qcanon : EdgeFn n := fun i x => match x i with | false => q i x | true => 0
  have hqc_mem : qcanon ∈ K_box t := by
    rw [mem_K_box_iff]
    intro i x
    cases hx : x i
    · simpa [qcanon, hx] using hq i x hx
    · simp [qcanon, hx]
  have hqc_star : ∀ x : Vertex n, Dstar qcanon x = Dstar q x := by
    intro x
    unfold Dstar
    apply Finset.sum_congr rfl
    intro i _
    cases hx : x i
    · simp [qcanon, hx]
    · simp [qcanon]
  let S : Set (EdgeFn n) := K_box t ∩ {p : EdgeFn n | ∀ x : Vertex n, Dstar p x = Dstar q x}
  have hS_ne : S.Nonempty := ⟨qcanon, hqc_mem, hqc_star⟩
  have hclosed : IsClosed {p : EdgeFn n | ∀ x : Vertex n, Dstar p x = Dstar q x} := by
    have heq : {p : EdgeFn n | ∀ x : Vertex n, Dstar p x = Dstar q x} =
        ⋂ x : Vertex n, (fun p : EdgeFn n => Dstar p x) ⁻¹' {Dstar q x} := by
      ext p; simp
    rw [heq]
    exact isClosed_iInter (fun x => isClosed_singleton.preimage (continuous_Dstar_at x))
  have hS_compact : IsCompact S := (isCompact_K_box t).inter_right hclosed
  obtain ⟨p, ⟨hp_box, hp_star⟩, hp_min⟩ :=
    hS_compact.exists_isMinOn hS_ne continuous_edgeNormSq.continuousOn
  refine ⟨p, hp_box, hp_star, ?_⟩
  -- Claim Eq. (3.5): `faceAlpha i j z p * faceBeta i j z p ≥ 0` for all faces `i < j, z i = false, z j = false`.
  have hface_nonneg : ∀ (i j : Fin n), i < j → ∀ z : Vertex n,
      z i = false → z j = false → 0 ≤ faceAlpha i j z p * faceBeta i j z p := by
    intro i j hij z hzi hzj
    by_contra hlt
    push Not at hlt
    set α := faceAlpha i j z p
    set β := faceBeta i j z p
    have hα_ne : α ≠ 0 := by intro h; rw [h, zero_mul] at hlt; linarith
    have hβ_ne : β ≠ 0 := by intro h; rw [h, mul_zero] at hlt; linarith
    set δ : ℝ := min |α| |β| / 2
    have hδ_pos : 0 < δ := by
      have : 0 < min |α| |β| := lt_min (abs_pos.mpr hα_ne) (abs_pos.mpr hβ_ne)
      dsimp only [δ]; linarith
    have hδ_le_α : 2 * δ ≤ |α| := by dsimp only [δ]; linarith [min_le_left |α| |β|]
    have hδ_le_β : 2 * δ ≤ |β| := by dsimp only [δ]; linarith [min_le_right |α| |β|]
    let s : ℝ := if 0 < α then δ else -δ
    let w : EdgeFn n := fun k y => p k y + facePerturb i j z s k y
    have hw_star : ∀ x : Vertex n, Dstar w x = Dstar q x := by
      intro x
      dsimp only [w]
      rw [Dstar_add, hp_star x, Dstar_facePerturb (ne_of_lt hij) hzi hzj s x, add_zero]
    have hp_abs : ∀ k y, y k = false → |p k y| ≤ t := by
      intro k y hy; have := (mem_K_box_iff.mp hp_box) k y; simpa [hy] using this
    have hp_zero : ∀ k y, y k = true → p k y = 0 := by
      intro k y hy; have := (mem_K_box_iff.mp hp_box) k y; simpa [hy] using this
    have hneq1 : z ≠ Function.update z j true := by
      intro h; have := congrFun h j; simp [hzj] at this
    have hneq2 : z ≠ Function.update z i true := by
      intro h; have := congrFun h i; simp [hzi] at this
    have hbetween : ∀ u v : ℝ, |u| ≤ t → |v| ≤ t →
        (u ≤ v ∧ 0 ≤ s ∧ s ≤ v - u ∨ v ≤ u ∧ s ≤ 0 ∧ v - u ≤ s) →
        |u + s| ≤ t ∧ |v - s| ≤ t := by
      intro u v hu hv hcases
      rw [abs_le] at hu hv; rw [abs_le, abs_le]
      rcases hcases with ⟨_, hs0, hle⟩ | ⟨_, hs0, hge⟩
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsign_a :
        (p i z ≤ p i (Function.update z j true) ∧ 0 ≤ s ∧ s ≤ α) ∨
        (p i (Function.update z j true) ≤ p i z ∧ s ≤ 0 ∧ α ≤ s) := by
      by_cases hα : 0 < α
      · left
        have hs : s = δ := by simp [s, hα]
        have hα_abs : |α| = α := abs_of_pos hα
        refine ⟨?_, by linarith, by linarith⟩
        dsimp only [α, faceAlpha] at hα; linarith
      · right
        have hα_neg : α < 0 := lt_of_le_of_ne (not_lt.mp hα) hα_ne
        have hs : s = -δ := by simp [s, hα]
        have hα_abs : |α| = -α := abs_of_neg hα_neg
        refine ⟨?_, by linarith, by linarith⟩
        dsimp only [α, faceAlpha] at hα_neg; linarith
    have hsign_b :
        (p j (Function.update z i true) ≤ p j z ∧ 0 ≤ s ∧ s ≤ -β) ∨
        (p j z ≤ p j (Function.update z i true) ∧ s ≤ 0 ∧ -β ≤ s) := by
      by_cases hα : 0 < α
      · left
        have hβ_neg : β < 0 := by nlinarith
        have hs : s = δ := by simp [s, hα]
        have hβ_abs : |β| = -β := abs_of_neg hβ_neg
        refine ⟨?_, by linarith, by linarith⟩
        dsimp only [β, faceBeta] at hβ_neg; linarith
      · right
        have hα_neg : α < 0 := lt_of_le_of_ne (not_lt.mp hα) hα_ne
        have hβ_pos : 0 < β := by nlinarith
        have hs : s = -δ := by simp [s, hα]
        have hβ_abs : |β| = β := abs_of_pos hβ_pos
        refine ⟨?_, by linarith, by linarith⟩
        dsimp only [β, faceBeta] at hβ_pos; linarith
    have ha_bounds := hbetween (p i z) (p i (Function.update z j true))
      (hp_abs i z hzi) (hp_abs i (Function.update z j true) (by simp [ne_of_lt hij, hzi]))
      (by simpa [α, faceAlpha] using hsign_a)
    have hb_bounds := hbetween (p j (Function.update z i true)) (p j z)
      (hp_abs j (Function.update z i true) (by simp [ne_of_gt hij, hzj])) (hp_abs j z hzj)
      (by
        rcases hsign_b with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · left; refine ⟨h1, h2, ?_⟩; dsimp only [β, faceBeta] at h3; linarith
        · right; refine ⟨h1, h2, ?_⟩; dsimp only [β, faceBeta] at h3; linarith)
    have hw_box : w ∈ K_box t := by
      rw [mem_K_box_iff]
      intro k y
      cases hy : y k
      · simp only
        dsimp only [w, facePerturb]
        split_ifs with h1 h2 h3 h4
        · rcases h1 with ⟨rfl, rfl⟩; exact ha_bounds.1
        · rcases h2 with ⟨rfl, rfl⟩; simpa [sub_eq_add_neg] using ha_bounds.2
        · rcases h3 with ⟨rfl, rfl⟩; simpa [sub_eq_add_neg] using hb_bounds.2
        · rcases h4 with ⟨rfl, rfl⟩; exact hb_bounds.1
        · rw [add_zero]; exact hp_abs k y hy
      · simp only
        have hp0 : p k y = 0 := hp_zero k y hy
        dsimp only [w, facePerturb]
        split_ifs with h1 h2 h3 h4
        · rcases h1 with ⟨rfl, rfl⟩; rw [hzi] at hy; exact (Bool.false_ne_true hy).elim
        · rcases h2 with ⟨rfl, rfl⟩
          have : Function.update z j true k = false := by simp [ne_of_lt hij, hzi]
          rw [this] at hy; exact (Bool.false_ne_true hy).elim
        · rcases h3 with ⟨rfl, rfl⟩; rw [hzj] at hy; exact (Bool.false_ne_true hy).elim
        · rcases h4 with ⟨rfl, rfl⟩
          have : Function.update z i true k = false := by simp [ne_of_gt hij, hzj]
          rw [this] at hy; exact (Bool.false_ne_true hy).elim
        · rw [hp0, add_zero]
    have hnorm_lt : edgeNormSq w < edgeNormSq p := by
      have hdiff := edgeNormSq_add_facePerturb (ne_of_lt hij) hzi hzj p s
      change edgeNormSq w - edgeNormSq p = 2 * s * (-α + β + 2 * s) at hdiff
      by_cases hα : 0 < α
      · have hs : s = δ := by simp [s, hα]
        have hβ_neg : β < 0 := by nlinarith
        have hα_abs : |α| = α := abs_of_pos hα
        have hβ_abs : |β| = -β := abs_of_neg hβ_neg
        have hneg : 2 * s * (-α + β + 2 * s) < 0 := by rw [hs]; nlinarith
        linarith
      · have hα_neg : α < 0 := lt_of_le_of_ne (not_lt.mp hα) hα_ne
        have hβ_pos : 0 < β := by nlinarith
        have hs : s = -δ := by simp [s, hα]
        have hα_abs : |α| = -α := abs_of_neg hα_neg
        have hβ_abs : |β| = β := abs_of_pos hβ_pos
        have hneg : 2 * s * (-α + β + 2 * s) < 0 := by rw [hs]; nlinarith
        linarith
    have hmin_le : edgeNormSq p ≤ edgeNormSq w := hp_min ⟨hw_box, hw_star⟩
    linarith
  -- Apply Eq. (3.4) (`half_vertNormSq_Dstar`).
  have hsq := half_vertNormSq_Dstar p
  have hDstar_eq : vertNormSq (Dstar p) = vertNormSq (Dstar q) := by
    unfold vertNormSq
    apply Finset.sum_congr rfl; intro x _; rw [hp_star x]
  have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      if i < j then
        ∑ z : Vertex n,
          match z i, z j with
          | false, false => faceAlpha i j z p * faceBeta i j z p
          | _, _ => 0
      else 0 := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    split_ifs with hij
    · apply Finset.sum_nonneg; intro z _
      cases hzi : z i <;> cases hzj : z j
      · exact hface_nonneg i j hij z hzi hzj
      · exact le_refl 0
      · exact le_refl 0
      · exact le_refl 0
    · exact le_refl 0
  have hle_half : edgeNormSq p ≤ (1 / 2 : ℝ) * vertNormSq (Dstar p) := by
    rw [hsq]; exact le_add_of_nonneg_right hsum_nn
  linarith

/-- **Lemma 3.1 (`arXiv:2612.33646`)** in the exact form of `Challenge.lean`. -/
theorem cycle_space_projection_bound_proof (n : ℕ) (hn : 1 ≤ n) (q : EdgeFn n) :
    ∃ p : EdgeFn n,
      (∀ x : Vertex n, Dstar p x = Dstar q x) ∧
      (∀ M : ℝ, (∀ (j : Fin n) (y : Vertex n), y j = false → |q j y| ≤ M) →
        ∀ (i : Fin n) (x : Vertex n), x i = false → |p i x| ≤ M) ∧
      2 * edgeNormSq p ≤ vertNormSq (Dstar q) := by
  let qcanon : EdgeFn n := fun i x => match x i with | false => q i x | true => 0
  let i0 : Fin n := ⟨0, by omega⟩
  let t : ℝ := Finset.univ.sup' ⟨(i0, fun _ => false), Finset.mem_univ _⟩
    (fun e : Fin n × Vertex n => |qcanon e.1 e.2|)
  have ht_nn : 0 ≤ t :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun e : Fin n × Vertex n => |qcanon e.1 e.2|)
        (Finset.mem_univ (i0, fun _ => false)))
  have hq_le_t : ∀ (i : Fin n) (x : Vertex n), x i = false → |q i x| ≤ t := by
    intro i x hx
    have h1 := Finset.le_sup' (f := fun e : Fin n × Vertex n => |qcanon e.1 e.2|)
      (Finset.mem_univ (i, x))
    simpa [qcanon, hx] using h1
  obtain ⟨p, hp_box, hp_star, hp_L2⟩ := cycle_space_projection_box q t ht_nn hq_le_t
  refine ⟨p, hp_star, ?_, hp_L2⟩
  intro M hM i x hx
  have ht_le_M : t ≤ M := by
    apply Finset.sup'_le
    intro ⟨j, y⟩ _
    cases hy : y j
    · simpa [qcanon, hy] using hM j y hy
    · simp only [qcanon, hy, abs_zero]
      exact le_trans (abs_nonneg (q i0 (fun _ => false))) (hM i0 (fun _ => false) rfl)
  have hp_le_t : |p i x| ≤ t := by
    have := (mem_K_box_iff.mp hp_box) i x
    simpa [hx] using this
  exact le_trans hp_le_t ht_le_M

/-! ### Proposition 2.1: Energy comparison `V_t(f) ≤ H_t(f)` and affine equality -/

lemma faceAlpha_eq_faceBeta_of_D {n : ℕ} {i j : Fin n} (hij : i ≠ j) {z : Vertex n}
    (hzi : z i = false) (hzj : z j = false) (f : Vertex n → ℝ) :
    faceAlpha i j z (D f) = faceBeta i j z (D f) := by
  unfold faceAlpha faceBeta D
  have h1 : Function.update z i false = z := update_self_eq z i hzi
  have h2 : Function.update z j false = z := update_self_eq z j hzj
  have h3 : Function.update (Function.update z j true) i false = Function.update z j true := by
    funext k; by_cases hki : k = i
    · subst hki; simp [hij, hzi]
    · simp [hki]
  have h4 : Function.update (Function.update z i true) j false = Function.update z i true := by
    funext k; by_cases hkj : k = j
    · subst hkj; simp [hij.symm, hzj]
    · simp [hkj]
  have hcomm := update_update_comm z hij true true
  rw [h1, h2, h3, h4, hcomm]
  ring

lemma isAffine_of_D_const {n : ℕ} (f : Vertex n → ℝ)
    (hconst : ∀ (i j : Fin n), i ≠ j → ∀ z : Vertex n,
      z i = false → z j = false →
      D f i (Function.update z j true) = D f i z) :
    IsAffine f := by
  let c : ℝ := f (fun _ => false)
  let a : Fin n → ℝ := fun i => D f i (fun _ => false)
  -- First show `D f i x = a i` for every `x` with `x i = false`, by induction on Hamming weight of `x`.
  have hD_eq : ∀ (k : ℕ) (i : Fin n) (x : Vertex n),
      (Finset.univ.filter (fun j : Fin n => x j = true)).card = k →
      x i = false → D f i x = a i := by
    intro k
    induction k with
    | zero =>
      intro i x hcard _
      have hx0 : x = fun _ => false := by
        funext j
        by_contra h
        have htrue : x j = true := by cases hx : x j <;> simp_all
        have hmem : j ∈ Finset.univ.filter (fun j : Fin n => x j = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
        have hpos : 0 < (Finset.univ.filter (fun j : Fin n => x j = true)).card :=
          Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      rw [hx0]
    | succ m ih =>
      intro i x hcard hxi
      have hne : (Finset.univ.filter (fun j : Fin n => x j = true)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      have hxj : x j = true := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := by
        intro h; subst h; rw [hxi] at hxj; exact Bool.false_ne_true hxj
      let z : Vertex n := Function.update x j false
      have hzi : z i = false := by simp [z, hij, hxi]
      have hzj : z j = false := by simp [z]
      have hx_eq : x = Function.update z j true := by
        funext r; by_cases hrj : r = j
        · subst hrj; simp [hxj]
        · simp [z, hrj]
      have hz_card : (Finset.univ.filter (fun r : Fin n => z r = true)).card = m := by
        have herase : Finset.univ.filter (fun r : Fin n => z r = true) =
            (Finset.univ.filter (fun r : Fin n => x r = true)).erase j := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hrj : r = j
          · subst hrj; simp [hzj]
          · simp [z, hrj]
        rw [herase, Finset.card_erase_of_mem hj, hcard]
        omega
      rw [hx_eq, hconst i j hij z hzi hzj]
      exact ih i z hz_card hzi
  -- Now prove `f x = c + ∑ i, a i * (x i).toNat` by induction on Hamming weight of `x`.
  refine ⟨c, a, ?_⟩
  suffices h : ∀ (k : ℕ) (x : Vertex n),
      (Finset.univ.filter (fun j : Fin n => x j = true)).card = k →
      f x = c + ∑ i : Fin n, a i * ((x i).toNat : ℝ) from
    fun x => h _ x rfl
  intro k
  induction k with
  | zero =>
    intro x hcard
    have hx0 : x = fun _ => false := by
      funext j
      by_contra hne
      have htrue : x j = true := by cases hx : x j <;> simp_all
      have hpos : 0 < (Finset.univ.filter (fun j : Fin n => x j = true)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩⟩
      omega
    rw [hx0]
    simp [c]
  | succ m ih =>
    intro x hcard
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun r : Fin n => x r = true)).card)
    have hxj : x j = true := (Finset.mem_filter.mp hj).2
    let y : Vertex n := Function.update x j false
    have hyj : y j = false := by simp [y]
    have hx_eq : x = Function.update y j true := by
      funext r; by_cases hrj : r = j
      · subst hrj; simp [hxj]
      · simp [y, hrj]
    have hy_card : (Finset.univ.filter (fun r : Fin n => y r = true)).card = m := by
      have herase : Finset.univ.filter (fun r : Fin n => y r = true) =
          (Finset.univ.filter (fun r : Fin n => x r = true)).erase j := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hrj : r = j
        · subst hrj; simp [hyj]
        · simp [y, hrj]
      rw [herase, Finset.card_erase_of_mem hj, hcard]
      omega
    have hfy := ih y hy_card
    have hstep : f x - f y = a j := by
      have h1 : D f j y = f x - f y := by
        unfold D; rw [← hx_eq, update_self_eq y j hyj]
      rw [← h1]
      exact hD_eq m j y hy_card hyj
    have hsum_diff : (∑ i : Fin n, a i * ((x i).toNat : ℝ)) =
        (∑ i : Fin n, a i * ((y i).toNat : ℝ)) + a j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have herase : ∑ i ∈ Finset.univ.erase j, a i * ((x i).toNat : ℝ) =
          ∑ i ∈ Finset.univ.erase j, a i * ((y i).toNat : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp [y, hij]
      rw [herase, hxj, hyj]
      simp; ring
    linarith

/-- **Proposition 2.1 (`arXiv:2612.33646`)**:
(1) `V_t(f) ≤ H_t(f)`,
(2) equality holds for every affine `f`,
(3) when `t ≥ E_∞(f)`, equality implies `f` is affine. -/
theorem energy_comparison_proof (n : ℕ) (_hn : 1 ≤ n) (f : Vertex n → ℝ) (t : ℝ) (ht : 0 < t) :
    V_t t f ≤ H_t t f ∧
    (IsAffine f → V_t t f = H_t t f) ∧
    ((∀ (i : Fin n) (x : Vertex n), x i = false → |f (Function.update x i true) - f x| ≤ t) →
      V_t t f = H_t t f → IsAffine f) := by
  -- Part 1: `V_t(f) ≤ H_t(f)`
  have hle : V_t t f ≤ H_t t f := by
    obtain ⟨q, hq_box, hV_eq⟩ := exists_max_dualVObj_eq_V_t t ht f
    have hq_abs : ∀ i x, x i = false → |q i x| ≤ t := by
      intro i x hx; have := (mem_K_box_iff.mp hq_box) i x; simpa [hx] using this
    obtain ⟨p, hp_box, hp_star, hp_L2⟩ := cycle_space_projection_box q t (le_of_lt ht) hq_abs
    have hp_abs : ∀ i x, x i = false → |p i x| ≤ t := by
      intro i x hx; have := (mem_K_box_iff.mp hp_box) i x; simpa [hx] using this
    have hip_eq : edgeIP (D f) p = edgeIP (D f) q := by
      rw [edgeIP_D_eq_vertIP_Dstar, edgeIP_D_eq_vertIP_Dstar]
      unfold vertIP
      apply Finset.sum_congr rfl; intro x _; rw [hp_star x]
    have hH := dualH_le_H_t t (le_of_lt ht) f p hp_abs
    unfold dualVObj at hV_eq
    linarith
  refine ⟨hle, ?_, ?_⟩
  · -- Part 2: affine `f` gives equality `V_t(f) = H_t(f)`
    rintro ⟨c, a, ha⟩
    let pstar : EdgeFn n := fun i x => match x i with | false => trunc t (a i) | true => 0
    have hp_abs : ∀ i x, x i = false → |pstar i x| ≤ t := by
      intro i x hx; simp only [pstar, hx]; exact abs_trunc_le (le_of_lt ht)
    have hDf : ∀ i x, x i = false → D f i x = a i := by
      intro i x hx
      unfold D
      rw [update_self_eq x i hx, ha (Function.update x i true), ha x]
      have hsub : (∑ j : Fin n, a j * ((Function.update x i true j).toNat : ℝ)) -
          (∑ j : Fin n, a j * ((x j).toNat : ℝ)) = a i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have her : ∑ j ∈ Finset.univ.erase i, a j * ((Function.update x i true j).toNat : ℝ) =
            ∑ j ∈ Finset.univ.erase i, a j * ((x j).toNat : ℝ) := by
          apply Finset.sum_congr rfl; intro j hj; simp [Finset.ne_of_mem_erase hj]
        rw [her, Function.update_self, hx]; simp
      linarith
    have hface_zero : ∀ (i j : Fin n), i < j → ∀ z : Vertex n,
        z i = false → z j = false → faceAlpha i j z pstar * faceBeta i j z pstar = 0 := by
      intro i j hij z hzi hzj
      unfold faceAlpha
      have h1 : Function.update z j true i = false := by simp [ne_of_lt hij, hzi]
      simp [pstar, hzi, h1]
    have hnorm_eq : (1 / 2 : ℝ) * vertNormSq (Dstar pstar) = edgeNormSq pstar := by
      rw [half_vertNormSq_Dstar pstar]
      refine add_eq_left.mpr ?_
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      split_ifs with hij
      · apply Finset.sum_eq_zero; intro z _
        cases hzi : z i <;> cases hzj : z j
        · exact hface_zero i j hij z hzi hzj
        · rfl
        · rfl
        · rfl
      · rfl
    have hH_eq : 2 * edgeIP (D f) pstar - edgeNormSq pstar = H_t t f := by
      unfold edgeIP edgeNormSq H_t edgeSum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      cases hx : x i
      · simp only [pstar, hx]
        have hD := hDf i x hx
        have hD' : f (Function.update x i true) - f x = a i := by
          unfold D at hD; rw [update_self_eq x i hx] at hD; exact hD
        rw [hD, hD']
        have hatt := huberPhi_attained (a := a i) (le_of_lt ht)
        linarith
      · simp
    have hV_ge : H_t t f ≤ V_t t f := by
      have h1 := dualVObj_le_V_t t (le_of_lt ht) f pstar hp_abs
      unfold dualVObj at h1
      linarith
    linarith
  · -- Part 3: when `t ≥ E_∞(f)` and `V_t(f) = H_t(f)`, `f` is affine.
    intro hbound heq
    obtain ⟨q, hq_box, hV_eq⟩ := exists_max_dualVObj_eq_V_t t ht f
    have hq_abs : ∀ i x, x i = false → |q i x| ≤ t := by
      intro i x hx; have := (mem_K_box_iff.mp hq_box) i x; simpa [hx] using this
    obtain ⟨p, hp_box, hp_star, hp_L2⟩ := cycle_space_projection_box q t (le_of_lt ht) hq_abs
    have hp_abs : ∀ i x, x i = false → |p i x| ≤ t := by
      intro i x hx; have := (mem_K_box_iff.mp hp_box) i x; simpa [hx] using this
    have hip_eq : edgeIP (D f) p = edgeIP (D f) q := by
      rw [edgeIP_D_eq_vertIP_Dstar, edgeIP_D_eq_vertIP_Dstar]
      unfold vertIP; apply Finset.sum_congr rfl; intro x _; rw [hp_star x]
    have hH_eq_E2 : H_t t f = edgeNormSq (D f) := by
      unfold H_t edgeNormSq edgeSum
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro x _
      cases hx : x i
      · simp only
        have hD : D f i x = f (Function.update x i true) - f x := by
          unfold D; rw [update_self_eq x i hx]
        rw [hD, huberPhi_eq_sq (hbound i x hx)]
      · rfl
    have hH_le := dualH_le_H_t t (le_of_lt ht) f p hp_abs
    unfold dualVObj at hV_eq
    have hdiff_zero : edgeNormSq (fun i x => D f i x - p i x) = 0 := by
      have hexp : edgeNormSq (fun i x => D f i x - p i x) =
          edgeNormSq (D f) - (2 * edgeIP (D f) p - edgeNormSq p) := by
        unfold edgeNormSq edgeIP edgeSum
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro x _
        cases x i <;> [ring; simp]
      have hnn : 0 ≤ edgeNormSq (fun i x => D f i x - p i x) := by
        unfold edgeNormSq edgeSum
        apply Finset.sum_nonneg; intro i _
        apply Finset.sum_nonneg; intro x _
        cases x i <;> [exact sq_nonneg _; exact le_refl 0]
      linarith
    have hp_eq_Df : ∀ (i : Fin n) (x : Vertex n), x i = false → p i x = D f i x := by
      intro i x hx
      unfold edgeNormSq edgeSum at hdiff_zero
      have hi0 : (∑ y : Vertex n, match y i with | false => (D f i y - p i y) ^ 2 | true => 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
          Finset.sum_nonneg (fun y _ => by cases y k <;> [exact sq_nonneg _; exact le_refl 0]))).mp
          hdiff_zero i (Finset.mem_univ i)
      have hx0 : (match x i with | false => (D f i x - p i x) ^ 2 | true => 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by
          cases y i <;> [exact sq_nonneg _; exact le_refl 0])).mp hi0 x (Finset.mem_univ x)
      simp only [hx] at hx0
      have hsub : D f i x - p i x = 0 := sq_eq_zero_iff.mp hx0
      linarith
    have hnorm_tight : (1 / 2 : ℝ) * vertNormSq (Dstar p) = edgeNormSq p := by
      have hDp_eq : vertNormSq (Dstar p) = vertNormSq (Dstar q) := by
        unfold vertNormSq; apply Finset.sum_congr rfl; intro x _; rw [hp_star x]
      linarith
    have hsum_sq_zero :
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j then
            ∑ z : Vertex n,
              match z i, z j with
              | false, false => (faceAlpha i j z (D f)) ^ 2
              | _, _ => 0
          else 0) = 0 := by
      have hsq := half_vertNormSq_Dstar p
      rw [hsq] at hnorm_tight
      have hzero_p : _ = (0 : ℝ) := add_left_cancel (hnorm_tight.trans (add_zero _).symm)
      refine Eq.trans ?_ hzero_p
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs with hij
      · apply Finset.sum_congr rfl; intro z _
        cases hzi : z i <;> cases hzj : z j
        · have ha_eq : faceAlpha i j z p = faceAlpha i j z (D f) := by
            unfold faceAlpha
            rw [hp_eq_Df i z hzi,
                hp_eq_Df i (Function.update z j true) (by simp [ne_of_lt hij, hzi])]
          have hb_eq : faceBeta i j z p = faceBeta i j z (D f) := by
            unfold faceBeta
            rw [hp_eq_Df j z hzj,
                hp_eq_Df j (Function.update z i true) (by simp [ne_of_gt hij, hzj])]
          rw [ha_eq, hb_eq, ← faceAlpha_eq_faceBeta_of_D (ne_of_lt hij) hzi hzj f, sq]
        · rfl
        · rfl
        · rfl
      · rfl
    apply isAffine_of_D_const
    intro i j hij z hzi hzj
    have hα_zero : faceAlpha i j z (D f) = 0 := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hi0 : (∑ j' : Fin n, if i < j' then
            ∑ z' : Vertex n, match z' i, z' j' with
              | false, false => (faceAlpha i j' z' (D f)) ^ 2 | _, _ => 0 else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
            Finset.sum_nonneg (fun j' _ => by
              split_ifs
              · exact Finset.sum_nonneg (fun z' _ => by
                  cases z' i' <;> cases z' j' <;> [exact sq_nonneg _; exact le_refl 0; exact le_refl 0; exact le_refl 0])
              · exact le_refl 0))).mp hsum_sq_zero i (Finset.mem_univ i)
        have hj0 : (if i < j then
            ∑ z' : Vertex n, match z' i, z' j with
              | false, false => (faceAlpha i j z' (D f)) ^ 2 | _, _ => 0 else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => by
            split_ifs
            · exact Finset.sum_nonneg (fun z' _ => by
                cases z' i <;> cases z' j' <;> [exact sq_nonneg _; exact le_refl 0; exact le_refl 0; exact le_refl 0])
            · exact le_refl 0)).mp hi0 j (Finset.mem_univ j)
        simp only [hlt, ↓reduceIte] at hj0
        have hz0 : (match z i, z j with | false, false => (faceAlpha i j z (D f)) ^ 2 | _, _ => 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ => by
            cases z' i <;> cases z' j <;> [exact sq_nonneg _; exact le_refl 0; exact le_refl 0; exact le_refl 0])).mp
            hj0 z (Finset.mem_univ z)
        simp only [hzi, hzj] at hz0
        exact sq_eq_zero_iff.mp hz0
      · -- j < i: extract `faceAlpha j i z (D f) = 0`, which equals `faceBeta j i z (D f) = faceAlpha i j z (D f)`.
        have hj0 : (∑ i' : Fin n, if j < i' then
            ∑ z' : Vertex n, match z' j, z' i' with
              | false, false => (faceAlpha j i' z' (D f)) ^ 2 | _, _ => 0 else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
            Finset.sum_nonneg (fun i' _ => by
              split_ifs
              · exact Finset.sum_nonneg (fun z' _ => by
                  cases z' j' <;> cases z' i' <;> [exact sq_nonneg _; exact le_refl 0; exact le_refl 0; exact le_refl 0])
              · exact le_refl 0))).mp hsum_sq_zero j (Finset.mem_univ j)
        have hi0 : (if j < i then
            ∑ z' : Vertex n, match z' j, z' i with
              | false, false => (faceAlpha j i z' (D f)) ^ 2 | _, _ => 0 else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => by
            split_ifs
            · exact Finset.sum_nonneg (fun z' _ => by
                cases z' j <;> cases z' i' <;> [exact sq_nonneg _; exact le_refl 0; exact le_refl 0; exact le_refl 0])
            · exact le_refl 0)).mp hj0 i (Finset.mem_univ i)
        simp only [hgt, ↓reduceIte] at hi0
        have hz0 : (match z j, z i with | false, false => (faceAlpha j i z (D f)) ^ 2 | _, _ => 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ => by
            cases z' j <;> cases z' i <;> [exact sq_nonneg _; exact le_refl 0; exact le_refl 0; exact le_refl 0])).mp
            hi0 z (Finset.mem_univ z)
        simp only [hzi, hzj] at hz0
        have hji : faceAlpha j i z (D f) = 0 := sq_eq_zero_iff.mp hz0
        have heq_ab := faceAlpha_eq_faceBeta_of_D (ne_of_lt hgt) hzj hzi f
        -- `faceBeta j i z (D f) = faceAlpha i j z (D f)` by definition!
        change faceBeta j i z (D f) = 0
        linarith
    unfold faceAlpha at hα_zero
    linarith

end

end HarperCoding
