module

public import HarperCoding.EdgeIsoperimetry
public import HarperCoding.CycleDuality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

public section

namespace HarperCoding

noncomputable section

/-! ### Compact-interval Huber mixture formula (variant of Eq. (2.2) without improper integrals) -/

lemma intervalIntegral_rpow_pos {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : α + 1 ≠ 0) :
    ∫ t in a..b, t ^ α = (b ^ (α + 1) - a ^ (α + 1)) / (α + 1) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => x ^ (α + 1) / (α + 1)) (t ^ α) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 := (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl (ne_of_gt ht_pos))).div_const (α + 1)
    rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ hα] at h1
  have hcont : ContinuousOn (fun t : ℝ => t ^ α) (Set.uIcc a b) := by
    refine ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl ?_)
    rw [Set.uIcc_of_le hab] at ht
    exact ne_of_gt (lt_of_lt_of_le ha ht.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, sub_div]

lemma continuousOn_huber_weight {d r a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => huberPhi t d * t ^ (r - 3)) (Set.uIcc a b) := by
  have hphi : Continuous (fun t : ℝ => huberPhi t d) := by
    unfold huberPhi
    exact (continuous_const.mul (continuous_const.min continuous_id)).sub
      ((continuous_const.min continuous_id).pow 2)
  have hpow : ContinuousOn (fun t : ℝ => t ^ (r - 3)) (Set.uIcc a b) := by
    refine ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl ?_)
    rw [Set.uIcc_of_le hab] at ht
    exact ne_of_gt (lt_of_lt_of_le ha ht.1)
  exact hphi.continuousOn.mul hpow

/-- Exact finite-interval Huber mixture formula for `0 < a ≤ |d| ≤ b` and `1 < r < 2`. -/
lemma huberPhi_intervalIntegral {d r a b : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) (ha : 0 < a) (had : a ≤ |d|) (hdb : |d| ≤ b) :
    ∫ t in a..b, huberPhi t d * t ^ (r - 3) =
    2 * |d| ^ r / (r * (r - 1) * (2 - r))
      - (2 * |d| / (r - 1)) * a ^ (r - 1)
      + (1 / r) * a ^ r
      - (|d| ^ 2 / (2 - r)) * b ^ (r - 2) := by
  set D0 : ℝ := |d|
  have hD0_pos : 0 < D0 := lt_of_lt_of_le ha had
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((continuousOn_huber_weight (d := d) (r := r) ha had).intervalIntegrable (μ := MeasureTheory.volume))
    ((continuousOn_huber_weight (d := d) (r := r) hD0_pos hdb).intervalIntegrable (μ := MeasureTheory.volume))
  rw [← hsplit]
  -- Left integral on [a, D0]: `t ≤ |d|`, so `huberPhi t d = 2 * t * D0 - t ^ 2`.
  have hleft_congr :
      ∫ t in a..D0, huberPhi t d * t ^ (r - 3) =
      ∫ t in a..D0, (2 * D0 * t ^ (r - 2) - t ^ (r - 1)) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le had] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [huberPhi_eq_lin ht.2]
    have ht1 : t * t ^ (r - 3) = t ^ (r - 2) := by
      have : r - 2 = 1 + (r - 3) := by ring
      rw [this, Real.rpow_add ht_pos, Real.rpow_one]
    have ht2 : t ^ 2 * t ^ (r - 3) = t ^ (r - 1) := by
      have : r - 1 = 2 + (r - 3) := by ring
      rw [this, Real.rpow_add ht_pos, Real.rpow_two]
    calc (2 * t * D0 - t ^ 2) * t ^ (r - 3)
        = 2 * D0 * (t * t ^ (r - 3)) - t ^ 2 * t ^ (r - 3) := by ring
      _ = 2 * D0 * t ^ (r - 2) - t ^ (r - 1) := by rw [ht1, ht2]
  have hcont_l1 : ContinuousOn (fun t : ℝ => 2 * D0 * t ^ (r - 2)) (Set.uIcc a D0) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id (fun t ht => by
      rw [Set.uIcc_of_le had] at ht; exact Or.inl (ne_of_gt (lt_of_lt_of_le ha ht.1))))
  have hcont_l2 : ContinuousOn (fun t : ℝ => t ^ (r - 1)) (Set.uIcc a D0) :=
    ContinuousOn.rpow_const continuousOn_id (fun t ht => by
      rw [Set.uIcc_of_le had] at ht; exact Or.inl (ne_of_gt (lt_of_lt_of_le ha ht.1)))
  have hleft :
      ∫ t in a..D0, huberPhi t d * t ^ (r - 3) =
      2 * D0 * ((D0 ^ (r - 1) - a ^ (r - 1)) / (r - 1)) - (D0 ^ r - a ^ r) / r := by
    rw [hleft_congr, intervalIntegral.integral_sub hcont_l1.intervalIntegrable hcont_l2.intervalIntegrable,
      intervalIntegral.integral_const_mul]
    have h1 := intervalIntegral_rpow_pos (α := r - 2) ha had (by linarith)
    have h2 := intervalIntegral_rpow_pos (α := r - 1) ha had (by linarith)
    have he1 : r - 2 + 1 = r - 1 := by ring
    have he2 : r - 1 + 1 = r := by ring
    rw [he1] at h1; rw [he2] at h2
    rw [h1, h2]
  -- Right integral on [D0, b]: `|d| ≤ t`, so `huberPhi t d = d^2 = D0^2`.
  have hright_congr :
      ∫ t in D0..b, huberPhi t d * t ^ (r - 3) =
      ∫ t in D0..b, D0 ^ 2 * t ^ (r - 3) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hdb] at ht
    rw [huberPhi_eq_sq ht.1]
    simp [D0, sq_abs]
  have hright :
      ∫ t in D0..b, huberPhi t d * t ^ (r - 3) =
      D0 ^ 2 * ((b ^ (r - 2) - D0 ^ (r - 2)) / (r - 2)) := by
    rw [hright_congr, intervalIntegral.integral_const_mul]
    have h3 := intervalIntegral_rpow_pos (α := r - 3) hD0_pos hdb (by linarith)
    have he3 : r - 3 + 1 = r - 2 := by ring
    rw [he3] at h3
    exact congrArg (D0 ^ 2 * ·) h3
  rw [hleft, hright]
  have hD1 : D0 * D0 ^ (r - 1) = D0 ^ r := by
    have : r = 1 + (r - 1) := by ring
    conv_rhs => rw [this, Real.rpow_add hD0_pos, Real.rpow_one]
  have hD2 : D0 ^ 2 * D0 ^ (r - 2) = D0 ^ r := by
    have : r = 2 + (r - 2) := by ring
    conv_rhs => rw [this, Real.rpow_add hD0_pos, Real.rpow_two]
  have hr0 : r ≠ 0 := by linarith
  have hr1' : r - 1 ≠ 0 := by linarith
  have hr2' : 2 - r ≠ 0 := by linarith
  have hr2'' : r - 2 ≠ 0 := by linarith
  have hstep1 :
      2 * D0 * ((D0 ^ (r - 1) - a ^ (r - 1)) / (r - 1)) =
      2 * D0 ^ r / (r - 1) - (2 * D0 / (r - 1)) * a ^ (r - 1) := by
    have : 2 * D0 * (D0 ^ (r - 1) - a ^ (r - 1)) = 2 * D0 ^ r - 2 * D0 * a ^ (r - 1) := by
      rw [← hD1]; ring
    field_simp [hr1']
    linarith
  have hstep2 :
      D0 ^ 2 * ((b ^ (r - 2) - D0 ^ (r - 2)) / (r - 2)) =
      D0 ^ r / (2 - r) - (D0 ^ 2 / (2 - r)) * b ^ (r - 2) := by
    have hmul : D0 ^ 2 * (b ^ (r - 2) - D0 ^ (r - 2)) = D0 ^ 2 * b ^ (r - 2) - D0 ^ r := by
      rw [← hD2]; ring
    field_simp [hr2', hr2'']
    rw [hmul]; ring
  rw [hstep1, hstep2]
  field_simp [hr0, hr1', hr2']
  ring

lemma edge_length_bounds {n : ℕ} (f : Vertex n ≃ Fin (2 ^ n)) (i : Fin n) (x : Vertex n)
    (hx : x i = false) :
    1 ≤ |((f (Function.update x i true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ∧
    |((f (Function.update x i true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ≤ (2 ^ n : ℝ) - 1 := by
  have hne_v : Function.update x i true ≠ x := by
    intro h; have := congrFun h i; simp [hx] at this
  have hne_val : (f (Function.update x i true) : ℕ) ≠ (f x : ℕ) :=
    fun h => hne_v (f.injective (Fin.ext h))
  have hlt1 : (f (Function.update x i true) : ℕ) < 2 ^ n := (f _).isLt
  have hlt2 : (f x : ℕ) < 2 ^ n := (f _).isLt
  set u := (f (Function.update x i true) : ℕ)
  set v := (f x : ℕ)
  constructor
  · rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have h1 : (1 : ℝ) ≤ (v : ℝ) - (u : ℝ) := by
        have hnat : 1 ≤ v - u := by omega
        have hv : ((v - u : ℕ) : ℝ) = (v : ℝ) - (u : ℝ) := Nat.cast_sub (le_of_lt hlt)
        rw [← hv]; exact_mod_cast hnat
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : (1 : ℝ) ≤ (u : ℝ) - (v : ℝ) := by
        have hv : ((u - v : ℕ) : ℝ) = (u : ℝ) - (v : ℝ) := Nat.cast_sub (le_of_lt hgt)
        rw [← hv]; exact_mod_cast (show 1 ≤ u - v by omega)
      rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_le]
    have hu_le : (u : ℝ) ≤ (2 ^ n : ℝ) - 1 := by
      have : u + 1 ≤ 2 ^ n := hlt1
      have hcast : ((u + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hv_le : (v : ℝ) ≤ (2 ^ n : ℝ) - 1 := by
      have : v + 1 ≤ 2 ^ n := hlt2
      have hcast : ((v + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
    have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith

lemma H_t_eq_E2_of_numbering {n : ℕ} (f : Vertex n ≃ Fin (2 ^ n)) {t : ℝ}
    (ht : (2 ^ n : ℝ) - 1 ≤ t) :
    H_t t (fun x => ((f x : ℕ) : ℝ)) = E2 (fun x => ((f x : ℕ) : ℝ)) := by
  unfold H_t E2 edgeSum
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro x _
  cases hx : x i
  · exact huberPhi_eq_sq (le_trans (edge_length_bounds f i x hx).2 ht)
  · rfl

lemma H_t_bin_le_H_t_numbering {n : ℕ} (hn : 1 ≤ n) (f : Vertex n ≃ Fin (2 ^ n))
    {t : ℝ} (ht : 0 < t) :
    H_t t (binVal (n := n)) ≤ H_t t (fun x => ((f x : ℕ) : ℝ)) := by
  have h1 := (energy_comparison_proof n hn (fun x => ((f x : ℕ) : ℝ)) t ht).1
  have h2 := rearrangement_energy_le_proof n hn f t ht
  have h3 := (energy_comparison_proof n hn (binVal (n := n)) t ht).2.1 (binVal_isAffine n)
  linarith

/-- **Section 2 (`r = 2` optimality and uniqueness, `arXiv:2612.33646`)**. -/
theorem harper_coding_r_eq_two_proof (n : ℕ) (hn : 1 ≤ n) (f : Vertex n ≃ Fin (2 ^ n)) :
    E2 (binVal (n := n)) ≤ E2 (fun x => ((f x : ℕ) : ℝ)) ∧
    (E2 (fun x => ((f x : ℕ) : ℝ)) = E2 (binVal (n := n)) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool), ∀ x : Vertex n,
        (f x : ℕ) = ∑ i : Fin n, (bne (x (σ i)) (c i)).toNat * 2 ^ (i : ℕ)) := by
  set t0 : ℝ := (2 ^ n : ℝ) - 1
  have ht0_pos : 0 < t0 := by
    have hpow : (2 : ℕ) ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hcast : (2 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hpow
    dsimp only [t0]; linarith
  have hHf : H_t t0 (fun x => ((f x : ℕ) : ℝ)) = E2 (fun x => ((f x : ℕ) : ℝ)) :=
    H_t_eq_E2_of_numbering f (le_refl t0)
  have hHbin : H_t t0 (binVal (n := n)) = E2 (binVal (n := n)) := by
    have hbin_eq : (fun x : Vertex n => ((binEquiv n x : ℕ) : ℝ)) = binVal := rfl
    rw [← hbin_eq]
    exact H_t_eq_E2_of_numbering (binEquiv n) (le_refl t0)
  have hle : E2 (binVal (n := n)) ≤ E2 (fun x => ((f x : ℕ) : ℝ)) := by
    rw [← hHf, ← hHbin]
    exact H_t_bin_le_H_t_numbering hn f ht0_pos
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro heq
    have hcomp_f := energy_comparison_proof n hn (fun x => ((f x : ℕ) : ℝ)) t0 ht0_pos
    have hcomp_b := energy_comparison_proof n hn (binVal (n := n)) t0 ht0_pos
    have hrearr := rearrangement_energy_le_proof n hn f t0 ht0_pos
    have hVb : V_t t0 (binVal (n := n)) = H_t t0 (binVal (n := n)) := hcomp_b.2.1 (binVal_isAffine n)
    have hVf_eq : V_t t0 (fun x => ((f x : ℕ) : ℝ)) = H_t t0 (fun x => ((f x : ℕ) : ℝ)) := by
      linarith
    have haff : IsAffine (fun x => ((f x : ℕ) : ℝ)) :=
      hcomp_f.2.2 (fun i x hx => (edge_length_bounds f i x hx).2) hVf_eq
    exact affine_numbering_eq_hyperAuto f haff
  · rintro ⟨σ, c, hc⟩
    exact E2_hyperAuto_bin σ c (fun x => ((f x : ℕ) : ℝ)) (fun x => by exact_mod_cast hc x)

/-- Integral of `H_t(g) * t ^ (r - 3)` over `[a, b]` for any numbering `g` when `0 < a ≤ 1` and `2^n ≤ b`. -/
lemma H_t_intervalIntegral_numbering {n : ℕ} (hn : 1 ≤ n) (g : Vertex n ≃ Fin (2 ^ n))
    {r a b : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : (2 ^ n : ℝ) ≤ b) :
    ∫ t in a..b, H_t t (fun x => ((g x : ℕ) : ℝ)) * t ^ (r - 3) =
    (2 / (r * (r - 1) * (2 - r))) * E_r r (fun x => ((g x : ℕ) : ℝ))
      - (2 / (r - 1)) * E1 (fun x => ((g x : ℕ) : ℝ)) * a ^ (r - 1)
      + (1 / r) * (edgeSum (n := n) (fun _ _ => (1 : ℝ))) * a ^ r
      - (1 / (2 - r)) * E2 (fun x => ((g x : ℕ) : ℝ)) * b ^ (r - 2) := by
  have hab : a ≤ b := by
    have hpow : (2 : ℕ) ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hcast : (2 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hpow
    linarith
  unfold H_t E_r E1 E2 edgeSum
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro i _
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_finsetSum _ (fun x _ => ?_)
    cases x i
    · exact continuousOn_huber_weight ha hab
    · simp only [zero_mul]; exact continuousOn_const
  have hdir : ∀ i : Fin n,
      (∫ t in a..b, ∑ x : Vertex n,
        (match x i with
          | false => huberPhi t (((g (Function.update x i true) : ℕ) : ℝ) - ((g x : ℕ) : ℝ))
          | true => 0) * t ^ (r - 3)) =
      (2 / (r * (r - 1) * (2 - r))) *
        (∑ x : Vertex n, match x i with
          | false => |((g (Function.update x i true) : ℕ) : ℝ) - ((g x : ℕ) : ℝ)| ^ r | true => 0)
      - (2 / (r - 1)) *
        (∑ x : Vertex n, match x i with
          | false => |((g (Function.update x i true) : ℕ) : ℝ) - ((g x : ℕ) : ℝ)| | true => 0) * a ^ (r - 1)
      + (1 / r) *
        (∑ x : Vertex n, match x i with | false => (1 : ℝ) | true => 0) * a ^ r
      - (1 / (2 - r)) *
        (∑ x : Vertex n, match x i with
          | false => (((g (Function.update x i true) : ℕ) : ℝ) - ((g x : ℕ) : ℝ)) ^ 2 | true => 0) * b ^ (r - 2) := by
    intro i
    rw [intervalIntegral.integral_finsetSum]
    swap
    · intro x _
      cases x i
      · exact (continuousOn_huber_weight ha hab).intervalIntegrable
      · simp only [zero_mul]; exact continuousOn_const.intervalIntegrable
    have hpt : ∀ x : Vertex n,
        (∫ t in a..b,
          (match x i with
            | false => huberPhi t (((g (Function.update x i true) : ℕ) : ℝ) - ((g x : ℕ) : ℝ))
            | true => 0) * t ^ (r - 3)) =
        (2 / (r * (r - 1) * (2 - r))) *
          (match x i with
            | false => |((g (Function.update x i true) : ℕ) : ℝ) - ((g x : ℕ) : ℝ)| ^ r | true => 0)
        - (2 / (r - 1)) *
          (match x i with
            | false => |((g (Function.update x i true) : ℕ) : ℝ) - ((g x : ℕ) : ℝ)| | true => 0) * a ^ (r - 1)
        + (1 / r) *
          (match x i with | false => (1 : ℝ) | true => 0) * a ^ r
        - (1 / (2 - r)) *
          (match x i with
            | false => (((g (Function.update x i true) : ℕ) : ℝ) - ((g x : ℕ) : ℝ)) ^ 2 | true => 0) * b ^ (r - 2) := by
      intro x
      cases hx : x i
      · simp only
        have hbd := edge_length_bounds g i x hx
        have hdb : |((g (Function.update x i true) : ℕ) : ℝ) - ((g x : ℕ) : ℝ)| ≤ b :=
          le_trans hbd.2 (by linarith)
        have hint := huberPhi_intervalIntegral hr1 hr2 ha (le_trans ha1 hbd.1) hdb
        rw [hint, sq_abs]
        ring
      · simp
    refine (Finset.sum_congr rfl fun x _ => hpt x).trans ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun i _ => hdir i).trans ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1

/-- **Theorem 1.1 (`arXiv:2612.33646`)**: For every `n ≥ 1`, `1 < r < 2`, and every numbering `f`
of `Q_n`, `E_r(bin) ≤ E_r(f)`, with equality iff `f` is obtained from `bin` by permuting and
complementing coordinates. -/
theorem harper_coding_main_proof (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr1 : 1 < r) (hr2 : r < 2)
    (f : Vertex n ≃ Fin (2 ^ n)) :
    E_r r (binVal (n := n)) ≤ E_r r (fun x => ((f x : ℕ) : ℝ)) ∧
    (E_r r (fun x => ((f x : ℕ) : ℝ)) = E_r r (binVal (n := n)) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool), ∀ x : Vertex n,
        (f x : ℕ) = ∑ i : Fin n, (bne (x (σ i)) (c i)).toNat * 2 ^ (i : ℕ)) := by
  set N : ℝ := (2 ^ n : ℝ)
  have hN_ge2 : 2 ≤ N := by
    have hpow : (2 : ℕ) ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    dsimp only [N]
    exact_mod_cast hpow
  -- Core quantitative inequality: `(E2 f - E2 bin) * N ^ (r - 3) ≤ (2 / (r(r-1)(2-r))) * (E_r f - E_r bin)`.
  have hcore :
      (E2 (fun x => ((f x : ℕ) : ℝ)) - E2 (binVal (n := n))) * N ^ (r - 3) ≤
      (2 / (r * (r - 1) * (2 - r))) *
        (E_r r (fun x => ((f x : ℕ) : ℝ)) - E_r r (binVal (n := n))) := by
    -- Prove via `∀ ε > 0, LHS ≤ RHS + ε` using explicit small `a` and large `b`.
    by_contra hlt
    push Not at hlt
    set ε : ℝ :=
      (E2 (fun x => ((f x : ℕ) : ℝ)) - E2 (binVal (n := n))) * N ^ (r - 3) -
      (2 / (r * (r - 1) * (2 - r))) *
        (E_r r (fun x => ((f x : ℕ) : ℝ)) - E_r r (binVal (n := n)))
    have hε : 0 < ε := by dsimp only [ε]; linarith
    set C1 : ℝ := (2 / (r - 1)) * |E1 (binVal (n := n)) - E1 (fun x => ((f x : ℕ) : ℝ))|
    set C2 : ℝ := (1 / (2 - r)) * |E2 (binVal (n := n)) - E2 (fun x => ((f x : ℕ) : ℝ))|
    have hC1_nn : 0 ≤ C1 := mul_nonneg (div_nonneg (by norm_num) (by linarith)) (abs_nonneg _)
    have hC2_nn : 0 ≤ C2 := mul_nonneg (div_nonneg (by norm_num) (by linarith)) (abs_nonneg _)
    -- Choose `a ∈ (0, 1]` with `C1 * a^(r - 1) < ε / 2`.
    set a : ℝ := min 1 ((ε / (2 * (C1 + 1))) ^ (1 / (r - 1)))
    have ha_pos : 0 < a := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε (by linarith)) _)
    have ha_le1 : a ≤ 1 := min_le_left _ _
    have ha_err : C1 * a ^ (r - 1) < ε / 2 := by
      have ha_le : a ≤ (ε / (2 * (C1 + 1))) ^ (1 / (r - 1)) := min_le_right _ _
      have hpow_le : a ^ (r - 1) ≤ ε / (2 * (C1 + 1)) := by
        calc a ^ (r - 1)
            ≤ ((ε / (2 * (C1 + 1))) ^ (1 / (r - 1))) ^ (r - 1) :=
              Real.rpow_le_rpow (le_of_lt ha_pos) ha_le (by linarith)
          _ = (ε / (2 * (C1 + 1))) ^ ((1 / (r - 1)) * (r - 1)) :=
              (Real.rpow_mul (le_of_lt (div_pos hε (by linarith))) _ _).symm
          _ = ε / (2 * (C1 + 1)) := by
              rw [one_div_mul_cancel (by linarith : r - 1 ≠ 0), Real.rpow_one]
      have h1 : C1 * a ^ (r - 1) ≤ C1 * (ε / (2 * (C1 + 1))) :=
        mul_le_mul_of_nonneg_left hpow_le hC1_nn
      have h2 : C1 * (ε / (2 * (C1 + 1))) < ε / 2 := by
        have hpos : 0 < 2 * (C1 + 1) := by linarith
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith
      linarith
    -- Choose `b ≥ N` with `C2 * b^(r - 2) < ε / 2`.
    set b : ℝ := max N ((2 * (C2 + 1) / ε) ^ (1 / (2 - r)))
    have hb_geN : N ≤ b := le_max_left _ _
    have hb_pos : 0 < b := by linarith
    have hb_err : C2 * b ^ (r - 2) < ε / 2 := by
      have hb_ge : (2 * (C2 + 1) / ε) ^ (1 / (2 - r)) ≤ b := le_max_right _ _
      have hbase_pos : 0 < 2 * (C2 + 1) / ε := div_pos (by linarith) hε
      have hpow_le : b ^ (r - 2) ≤ ε / (2 * (C2 + 1)) := by
        have h1 : b ^ (r - 2) ≤ ((2 * (C2 + 1) / ε) ^ (1 / (2 - r))) ^ (r - 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hbase_pos _) hb_ge (by linarith)
        have h2 : ((2 * (C2 + 1) / ε) ^ (1 / (2 - r))) ^ (r - 2) = (2 * (C2 + 1) / ε) ^ (-1 : ℝ) := by
          rw [← Real.rpow_mul (le_of_lt hbase_pos)]
          congr 1
          have hne : 2 - r ≠ 0 := by linarith
          field_simp [hne]; ring
        have h3 : (2 * (C2 + 1) / ε) ^ (-1 : ℝ) = ε / (2 * (C2 + 1)) := by
          rw [Real.rpow_neg_one, inv_div]
        linarith
      have h1 : C2 * b ^ (r - 2) ≤ C2 * (ε / (2 * (C2 + 1))) :=
        mul_le_mul_of_nonneg_left hpow_le hC2_nn
      have h2 : C2 * (ε / (2 * (C2 + 1))) < ε / 2 := by
        have hpos : 0 < 2 * (C2 + 1) := by linarith
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith
      linarith
    -- Evaluate `∫ t in a..b, (H_t t f - H_t t bin) * t ^ (r - 3)` two ways.
    have hbin_eq : (fun x : Vertex n => ((binEquiv n x : ℕ) : ℝ)) = binVal := rfl
    have hInt_f := H_t_intervalIntegral_numbering hn f hr1 hr2 ha_pos ha_le1 hb_geN
    have hInt_b := H_t_intervalIntegral_numbering hn (binEquiv n) hr1 hr2 ha_pos ha_le1 hb_geN
    rw [hbin_eq] at hInt_b
    have hcont_g : ∀ g : Vertex n → ℝ, ∀ u v : ℝ, 0 < u → u ≤ v →
        ContinuousOn (fun t : ℝ => H_t t g * t ^ (r - 3)) (Set.uIcc u v) := by
      intro g u v hu huv
      unfold H_t edgeSum
      simp_rw [Finset.sum_mul]
      refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun x _ => ?_))
      cases x i
      · exact continuousOn_huber_weight hu huv
      · simp only [zero_mul]; exact continuousOn_const
    have hdiff_int :
        ∫ t in a..b, (H_t t (fun x => ((f x : ℕ) : ℝ)) - H_t t (binVal (n := n))) * t ^ (r - 3) =
        (2 / (r * (r - 1) * (2 - r))) *
          (E_r r (fun x => ((f x : ℕ) : ℝ)) - E_r r (binVal (n := n)))
        + (2 / (r - 1)) * (E1 (binVal (n := n)) - E1 (fun x => ((f x : ℕ) : ℝ))) * a ^ (r - 1)
        + (1 / (2 - r)) * (E2 (binVal (n := n)) - E2 (fun x => ((f x : ℕ) : ℝ))) * b ^ (r - 2) := by
      have hsub_fn :
          (fun t : ℝ => (H_t t (fun x => ((f x : ℕ) : ℝ)) - H_t t (binVal (n := n))) * t ^ (r - 3)) =
          fun t : ℝ => H_t t (fun x => ((f x : ℕ) : ℝ)) * t ^ (r - 3) -
            H_t t (binVal (n := n)) * t ^ (r - 3) := by funext t; ring
      rw [hsub_fn, intervalIntegral.integral_sub
        (hcont_g _ a b ha_pos (by linarith)).intervalIntegrable
        (hcont_g _ a b ha_pos (by linarith)).intervalIntegrable, hInt_f, hInt_b]
      ring
    -- Lower bound the integral via `[a, N-1] ∪ [N-1, N] ∪ [N, b]`.
    set Fint : ℝ → ℝ := fun t =>
      (H_t t (fun x => ((f x : ℕ) : ℝ)) - H_t t (binVal (n := n))) * t ^ (r - 3)
    have hFint_cont : ∀ u v : ℝ, 0 < u → u ≤ v → ContinuousOn Fint (Set.uIcc u v) := by
      intro u v hu huv
      have heq : Fint = fun t => H_t t (fun x => ((f x : ℕ) : ℝ)) * t ^ (r - 3) -
          H_t t (binVal (n := n)) * t ^ (r - 3) := by funext t; dsimp only [Fint]; ring
      rw [heq]
      exact (hcont_g _ u v hu huv).sub (hcont_g _ u v hu huv)
    have hFint_nn : ∀ t : ℝ, 0 < t → 0 ≤ Fint t := by
      intro t ht
      dsimp only [Fint]
      exact mul_nonneg (sub_nonneg.mpr (H_t_bin_le_H_t_numbering hn f ht))
        (le_of_lt (Real.rpow_pos_of_pos ht _))
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      ((hFint_cont a (N - 1) ha_pos (by linarith)).intervalIntegrable (μ := MeasureTheory.volume))
      ((hFint_cont (N - 1) N (by linarith) (by linarith)).intervalIntegrable (μ := MeasureTheory.volume))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      ((hFint_cont a N ha_pos (by linarith)).intervalIntegrable (μ := MeasureTheory.volume))
      ((hFint_cont N b (by linarith) hb_geN).intervalIntegrable (μ := MeasureTheory.volume))
    have hI1_nn : 0 ≤ ∫ t in a..(N - 1), Fint t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t ht => hFint_nn t (lt_of_lt_of_le ha_pos ht.1))
    have hI3_nn : 0 ≤ ∫ t in N..b, Fint t :=
      intervalIntegral.integral_nonneg hb_geN (fun t ht => hFint_nn t (by linarith [ht.1]))
    have hI2_ge : (E2 (fun x => ((f x : ℕ) : ℝ)) - E2 (binVal (n := n))) * N ^ (r - 3) ≤
        ∫ t in (N - 1)..N, Fint t := by
      have hmono := intervalIntegral.integral_mono_on (a := N - 1) (b := N) (by linarith)
        (continuousOn_const.intervalIntegrable (μ := MeasureTheory.volume))
        ((hFint_cont (N - 1) N (by linarith) (by linarith)).intervalIntegrable (μ := MeasureTheory.volume))
        (fun t ht => by
          dsimp only [Fint]
          have hHf_t : H_t t (fun x => ((f x : ℕ) : ℝ)) = E2 (fun x => ((f x : ℕ) : ℝ)) :=
            H_t_eq_E2_of_numbering f ht.1
          have hHb_t : H_t t (binVal (n := n)) = E2 (binVal (n := n)) := by
            rw [← hbin_eq]; exact H_t_eq_E2_of_numbering (binEquiv n) ht.1
          rw [hHf_t, hHb_t]
          have hE2_nn : 0 ≤ E2 (fun x => ((f x : ℕ) : ℝ)) - E2 (binVal (n := n)) :=
            sub_nonneg.mpr (harper_coding_r_eq_two_proof n hn f).1
          have ht_pow : N ^ (r - 3) ≤ t ^ (r - 3) :=
            Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)
          exact mul_le_mul_of_nonneg_left ht_pow hE2_nn)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : N - (N - 1) = 1 := by ring
      rw [hlen, one_mul] at hmono
      exact hmono
    have hlow : (E2 (fun x => ((f x : ℕ) : ℝ)) - E2 (binVal (n := n))) * N ^ (r - 3) ≤
        ∫ t in a..b, Fint t := by linarith
    have herr1 : (2 / (r - 1)) * (E1 (binVal (n := n)) - E1 (fun x => ((f x : ℕ) : ℝ))) * a ^ (r - 1) ≤
        C1 * a ^ (r - 1) := by
      have ha_nn : 0 ≤ a ^ (r - 1) := le_of_lt (Real.rpow_pos_of_pos ha_pos _)
      have h2_nn : 0 ≤ 2 / (r - 1) := div_nonneg (by norm_num) (by linarith)
      have hle_abs : E1 (binVal (n := n)) - E1 (fun x => ((f x : ℕ) : ℝ)) ≤
          |E1 (binVal (n := n)) - E1 (fun x => ((f x : ℕ) : ℝ))| := le_abs_self _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_abs h2_nn) ha_nn
    have herr2 : (1 / (2 - r)) * (E2 (binVal (n := n)) - E2 (fun x => ((f x : ℕ) : ℝ))) * b ^ (r - 2) ≤
        C2 * b ^ (r - 2) := by
      have hb_nn : 0 ≤ b ^ (r - 2) := le_of_lt (Real.rpow_pos_of_pos hb_pos _)
      have h2_nn : 0 ≤ 1 / (2 - r) := div_nonneg (by norm_num) (by linarith)
      have hle_abs : E2 (binVal (n := n)) - E2 (fun x => ((f x : ℕ) : ℝ)) ≤
          |E2 (binVal (n := n)) - E2 (fun x => ((f x : ℕ) : ℝ))| := le_abs_self _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_abs h2_nn) hb_nn
    change (E2 (fun x => ((f x : ℕ) : ℝ)) - E2 (binVal (n := n))) * N ^ (r - 3) ≤ _ at hlow
    dsimp only [Fint] at hlow
    linarith
  have hc_pos : 0 < 2 / (r * (r - 1) * (2 - r)) :=
    div_pos (by norm_num) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  have hE2_le := (harper_coding_r_eq_two_proof n hn f).1
  have hN_pow_pos : 0 < N ^ (r - 3) := Real.rpow_pos_of_pos (by linarith) _
  have hEr_le : E_r r (binVal (n := n)) ≤ E_r r (fun x => ((f x : ℕ) : ℝ)) := by
    have hnn : 0 ≤ (E2 (fun x => ((f x : ℕ) : ℝ)) - E2 (binVal (n := n))) * N ^ (r - 3) :=
      mul_nonneg (sub_nonneg.mpr hE2_le) (le_of_lt hN_pow_pos)
    have hprod_nn : 0 ≤ (2 / (r * (r - 1) * (2 - r))) *
        (E_r r (fun x => ((f x : ℕ) : ℝ)) - E_r r (binVal (n := n))) := le_trans hnn hcore
    have hdiff_nn : 0 ≤ E_r r (fun x => ((f x : ℕ) : ℝ)) - E_r r (binVal (n := n)) :=
      nonneg_of_mul_nonneg_right hprod_nn hc_pos
    linarith
  refine ⟨hEr_le, ⟨?_, ?_⟩⟩
  · intro heq
    rw [heq, sub_self, mul_zero] at hcore
    have hE2_sub_le : E2 (fun x => ((f x : ℕ) : ℝ)) - E2 (binVal (n := n)) ≤ 0 :=
      nonpos_of_mul_nonpos_left hcore hN_pow_pos
    have hE2_eq : E2 (fun x => ((f x : ℕ) : ℝ)) = E2 (binVal (n := n)) := by linarith
    exact (harper_coding_r_eq_two_proof n hn f).2.mp hE2_eq
  · rintro ⟨σ, c, hc⟩
    exact E_r_hyperAuto_bin r σ c (fun x => ((f x : ℕ) : ℝ)) (fun x => by exact_mod_cast hc x)

/-! ### Section 4 Example: Binary numbering is not optimal for `r > 2` and large `n` -/

/-- Involution swapping `4j - 1 ↔ 4j` for `1 ≤ j < 2^(n-2)` on `{0, ..., N - 1}`. -/
@[expose] def swapNat (N k : ℕ) : ℕ :=
  if 0 < k ∧ k % 4 = 0 then k - 1
  else if k + 1 < N ∧ k % 4 = 3 then k + 1
  else k

lemma swapNat_lt {N k : ℕ} (hk : k < N) : swapNat N k < N := by
  unfold swapNat
  split_ifs <;> omega

lemma swapNat_involutive {N k : ℕ} (h4 : 4 ∣ N) (hk : k < N) :
    swapNat N (swapNat N k) = k := by
  obtain ⟨m, rfl⟩ := h4
  unfold swapNat
  split_ifs <;> omega

/-- Permutation `π_n` of `Fin (2 ^ n)` swapping `4j - 1 ↔ 4j`. -/
@[expose] def swapPerm (n : ℕ) (hn : 3 ≤ n) : Equiv.Perm (Fin (2 ^ n)) :=
  have h4 : 4 ∣ 2 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have : 2 ^ (m + 3) = 4 * (2 * 2 ^ m) := by ring
    rw [this]; exact dvd_mul_right 4 _
  { toFun := fun k => ⟨swapNat (2 ^ n) k.1, swapNat_lt k.isLt⟩
    invFun := fun k => ⟨swapNat (2 ^ n) k.1, swapNat_lt k.isLt⟩
    left_inv := fun k => Fin.ext (swapNat_involutive h4 k.isLt)
    right_inv := fun k => Fin.ext (swapNat_involutive h4 k.isLt) }

lemma abs_nat_sub_eq_of_le {a b : ℕ} (h : a ≤ b) :
    |(b : ℝ) - (a : ℝ)| = ((b - a : ℕ) : ℝ) := by
  have h1 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  rw [abs_of_nonneg (by linarith), Nat.cast_sub h]

lemma card_lower_endpoints {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (Finset.univ.filter (fun x : Vertex n => x i = false)).card = 2 ^ (n - 1) := by
  have htot : (Finset.univ.filter (fun x : Vertex n => x i = false)).card +
      (Finset.univ.filter (fun x : Vertex n => x i = true)).card = 2 ^ n := by
    have hdisj : Disjoint (Finset.univ.filter (fun x : Vertex n => x i = false))
        (Finset.univ.filter (fun x : Vertex n => x i = true)) := by
      rw [Finset.disjoint_left]; intro x h0 h1
      have hf := (Finset.mem_filter.mp h0).2
      have ht := (Finset.mem_filter.mp h1).2
      rw [hf] at ht; exact Bool.false_ne_true ht
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : Finset.univ.filter (fun x : Vertex n => x i = false) ∪
        Finset.univ.filter (fun x : Vertex n => x i = true) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> simp
    rw [hunion]; simp
  have heq : (Finset.univ.filter (fun x : Vertex n => x i = false)).card =
      (Finset.univ.filter (fun x : Vertex n => x i = true)).card := by
    refine Finset.card_bij (fun x _ => flipCoord i x)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [flipCoord_apply_same, (Finset.mem_filter.mp hx).2]⟩)
      (fun _ _ _ _ h => (flipCoordEquiv i).injective h)
      (fun y hy => ⟨flipCoord i y,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [flipCoord_apply_same, (Finset.mem_filter.mp hy).2]⟩,
        flipCoord_involutive i y⟩)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  omega

/-- **Section 4 Example (`arXiv:2612.33646`)**: For every `r > 2`, there exists `N₀ ≥ 3` such that
for all `n ≥ N₀`, the modified binary numbering `A_n` strictly beats `bin` for `E_r`. -/
theorem binary_not_optimal_for_r_gt_two_proof (r : ℝ) (hr : 2 < r) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ f : Vertex n ≃ Fin (2 ^ n),
        E_r r (fun x => ((f x : ℕ) : ℝ)) < E_r r (binVal (n := n)) := by
  -- Pick explicit N₀ ≥ 3 such that `(2^(n-2))^(r-2) > (3^r - 1) / (r * 2^(2 - r))`.
  set K : ℝ := (3 ^ r - 1) / (r * (2 : ℝ) ^ (2 - r)) + 1
  have h3r : (1 : ℝ) < 3 ^ r := by
    calc (1 : ℝ) = 1 ^ r := (Real.one_rpow r).symm
      _ < 3 ^ r := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith)
  have hdenom_pos : 0 < r * (2 : ℝ) ^ (2 - r) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  have hK_pos : 0 < K := by
    have : 0 < (3 ^ r - 1) / (r * (2 : ℝ) ^ (2 - r)) := div_pos (by linarith) hdenom_pos
    dsimp only [K]; linarith
  set N₀ : ℕ := max 3 (⌈K ^ (1 / (r - 2))⌉₊ + 3)
  refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have h4 : 4 ∣ 2 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
    have : 2 ^ (m + 3) = 4 * (2 * 2 ^ m) := by ring
    rw [this]; exact dvd_mul_right 4 _
  let f : Vertex n ≃ Fin (2 ^ n) := (binEquiv n).trans (swapPerm n hn3)
  refine ⟨f, ?_⟩
  -- Compute `E_r r f - E_r r bin` direction by direction.
  have hf_val : ∀ x : Vertex n, (f x : ℕ) = swapNat (2 ^ n) (binNat x) := fun _ => rfl
  have hbin_diff : ∀ (i : Fin n) (x : Vertex n), x i = false →
      |binVal (Function.update x i true) - binVal x| = ((2 ^ (i : ℕ) : ℕ) : ℝ) := by
    intro i x hx
    rw [binVal_update_true x i hx, abs_of_pos (by positivity)]
    push_cast; rfl
  have hdiff_sum : E_r r (fun x => ((f x : ℕ) : ℝ)) - E_r r (binVal (n := n)) =
      ∑ i : Fin n, ∑ x : Vertex n,
        match x i with
        | false =>
          |((f (Function.update x i true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r -
            ((2 ^ (i : ℕ) : ℕ) : ℝ) ^ r
        | true => 0 := by
    unfold E_r edgeSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    cases hx : x i
    · dsimp only; rw [hbin_diff i x hx]
    · simp
  -- Bound each direction `i : Fin n`.
  have hdir0 :
      (∑ x : Vertex n, match x ⟨0, by omega⟩ with
        | false => |((f (Function.update x ⟨0, by omega⟩ true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r -
            ((2 ^ (0 : ℕ) : ℕ) : ℝ) ^ r
        | true => 0) ≤ ((2 ^ (n - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ r - 1) := by
    have hpt : ∀ x : Vertex n,
        (match x ⟨0, by omega⟩ with
          | false => |((f (Function.update x ⟨0, by omega⟩ true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r -
              ((2 ^ (0 : ℕ) : ℕ) : ℝ) ^ r
          | true => 0) ≤
        if x ⟨0, by omega⟩ = false then (2 : ℝ) ^ r - 1 else 0 := by
      intro x
      cases hx : x ⟨0, by omega⟩
      · simp only [↓reduceIte, pow_zero, Nat.cast_one, Real.one_rpow]
        rw [hf_val, hf_val, binNat_update_true x ⟨0, by omega⟩ hx]
        simp only [pow_zero]
        set k := binNat x
        have hk_lt : k + 1 < 2 ^ n := by
          have := binNat_lt (Function.update x ⟨0, by omega⟩ true)
          rw [binNat_update_true x ⟨0, by omega⟩ hx] at this; simpa using this
        have hk_even : k % 2 = 0 := by
          have htb := binNat_testBit x ⟨0, by omega⟩
          rw [hx, Nat.testBit_eq_decide_div_mod_eq] at htb
          simp only [pow_zero, Nat.div_one, decide_eq_false_iff_not] at htb
          omega
        have hstep : swapNat (2 ^ n) k ≤ swapNat (2 ^ n) (k + 1) ∧
            swapNat (2 ^ n) (k + 1) - swapNat (2 ^ n) k ≤ 2 := by
          obtain ⟨m, hm⟩ := h4
          unfold swapNat; split_ifs <;> omega
        rw [abs_nat_sub_eq_of_le hstep.1]
        have hle2 : ((swapNat (2 ^ n) (k + 1) - swapNat (2 ^ n) k : ℕ) : ℝ) ≤ 2 := by
          exact_mod_cast hstep.2
        have hpow : ((swapNat (2 ^ n) (k + 1) - swapNat (2 ^ n) k : ℕ) : ℝ) ^ r ≤ (2 : ℝ) ^ r :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle2 (by linarith)
        linarith
      · simp
    calc (∑ x : Vertex n, match x ⟨0, by omega⟩ with
            | false => |((f (Function.update x ⟨0, by omega⟩ true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r -
                ((2 ^ (0 : ℕ) : ℕ) : ℝ) ^ r
            | true => 0)
        ≤ ∑ x : Vertex n, if x ⟨0, by omega⟩ = false then (2 : ℝ) ^ r - 1 else 0 :=
          Finset.sum_le_sum (fun x _ => hpt x)
      _ = ((Finset.univ.filter (fun x : Vertex n => x ⟨0, by omega⟩ = false)).card : ℝ) *
            ((2 : ℝ) ^ r - 1) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ((2 ^ (n - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ r - 1) := by
          rw [card_lower_endpoints (by omega) ⟨0, by omega⟩]
  have hdir1 :
      (∑ x : Vertex n, match x ⟨1, by omega⟩ with
        | false => |((f (Function.update x ⟨1, by omega⟩ true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r -
            ((2 ^ (1 : ℕ) : ℕ) : ℝ) ^ r
        | true => 0) ≤ ((2 ^ (n - 1) : ℕ) : ℝ) * ((3 : ℝ) ^ r - (2 : ℝ) ^ r) := by
    have hpt : ∀ x : Vertex n,
        (match x ⟨1, by omega⟩ with
          | false => |((f (Function.update x ⟨1, by omega⟩ true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r -
              ((2 ^ (1 : ℕ) : ℕ) : ℝ) ^ r
          | true => 0) ≤
        if x ⟨1, by omega⟩ = false then (3 : ℝ) ^ r - (2 : ℝ) ^ r else 0 := by
      intro x
      cases hx : x ⟨1, by omega⟩
      · simp only [↓reduceIte, pow_one, Nat.cast_ofNat]
        rw [hf_val, hf_val, binNat_update_true x ⟨1, by omega⟩ hx]
        simp only [pow_one]
        set k := binNat x
        have hk_lt : k + 2 < 2 ^ n := by
          have := binNat_lt (Function.update x ⟨1, by omega⟩ true)
          rw [binNat_update_true x ⟨1, by omega⟩ hx] at this; simpa using this
        have hk_bit1 : (k / 2) % 2 = 0 := by
          have htb := binNat_testBit x ⟨1, by omega⟩
          rw [hx, Nat.testBit_eq_decide_div_mod_eq] at htb
          simp only [pow_one, decide_eq_false_iff_not] at htb
          omega
        have hstep : swapNat (2 ^ n) k ≤ swapNat (2 ^ n) (k + 2) ∧
            swapNat (2 ^ n) (k + 2) - swapNat (2 ^ n) k ≤ 3 := by
          obtain ⟨m, hm⟩ := h4
          unfold swapNat; split_ifs <;> omega
        rw [abs_nat_sub_eq_of_le hstep.1]
        have hle3 : ((swapNat (2 ^ n) (k + 2) - swapNat (2 ^ n) k : ℕ) : ℝ) ≤ 3 := by
          exact_mod_cast hstep.2
        have hpow : ((swapNat (2 ^ n) (k + 2) - swapNat (2 ^ n) k : ℕ) : ℝ) ^ r ≤ (3 : ℝ) ^ r :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle3 (by linarith)
        linarith
      · simp
    calc (∑ x : Vertex n, match x ⟨1, by omega⟩ with
            | false => |((f (Function.update x ⟨1, by omega⟩ true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r -
                ((2 ^ (1 : ℕ) : ℕ) : ℝ) ^ r
            | true => 0)
        ≤ ∑ x : Vertex n, if x ⟨1, by omega⟩ = false then (3 : ℝ) ^ r - (2 : ℝ) ^ r else 0 :=
          Finset.sum_le_sum (fun x _ => hpt x)
      _ = ((Finset.univ.filter (fun x : Vertex n => x ⟨1, by omega⟩ = false)).card : ℝ) *
            ((3 : ℝ) ^ r - (2 : ℝ) ^ r) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ((2 ^ (n - 1) : ℕ) : ℝ) * ((3 : ℝ) ^ r - (2 : ℝ) ^ r) := by
          rw [card_lower_endpoints (by omega) ⟨1, by omega⟩]
  -- For every direction `i ≥ 2`, every edge has length `≤ 2^i`, so the sum is `≤ 0`.
  have hdir_ge2_pt : ∀ (i : Fin n), 2 ≤ (i : ℕ) → ∀ x : Vertex n,
      (match x i with
        | false => |((f (Function.update x i true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r -
            ((2 ^ (i : ℕ) : ℕ) : ℝ) ^ r
        | true => 0) ≤ 0 := by
    intro i hi x
    cases hx : x i
    · simp only
      rw [hf_val, hf_val, binNat_update_true x i hx]
      set k := binNat x
      have hk_lt : k + 2 ^ (i : ℕ) < 2 ^ n := by
        have := binNat_lt (Function.update x i true)
        rwa [binNat_update_true x i hx] at this
      have h4i : 4 ∣ 2 ^ (i : ℕ) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi
        rw [hm]; have : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
        rw [this]; exact dvd_mul_right 4 _
      have hstep : swapNat (2 ^ n) k ≤ swapNat (2 ^ n) (k + 2 ^ (i : ℕ)) ∧
          swapNat (2 ^ n) (k + 2 ^ (i : ℕ)) - swapNat (2 ^ n) k ≤ 2 ^ (i : ℕ) := by
        obtain ⟨m, hm⟩ := h4
        obtain ⟨q, hq⟩ := h4i
        have hq_pos : 1 ≤ q := by
          have : 0 < 2 ^ (i : ℕ) := by positivity
          omega
        unfold swapNat; split_ifs <;> omega
      rw [abs_nat_sub_eq_of_le hstep.1]
      have hle : ((swapNat (2 ^ n) (k + 2 ^ (i : ℕ)) - swapNat (2 ^ n) k : ℕ) : ℝ) ≤
          ((2 ^ (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast hstep.2
      have hpow : ((swapNat (2 ^ n) (k + 2 ^ (i : ℕ)) - swapNat (2 ^ n) k : ℕ) : ℝ) ^ r ≤
          ((2 ^ (i : ℕ) : ℕ) : ℝ) ^ r :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by linarith)
      linarith
    · simp
  -- For direction `i_top = n - 1` (`≥ 2`), the two vertices `v_0` and `v_{2^(n-1) - 1}` each drop length to `2^(n-1) - 1`.
  let i_top : Fin n := ⟨n - 1, by omega⟩
  have hi_top_ge2 : 2 ≤ (i_top : ℕ) := by dsimp only [i_top]; omega
  let v0 : Vertex n := fun _ => false
  let v1 : Vertex n := (binEquiv n).symm ⟨2 ^ (n - 1) - 1,
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩
  have hv0_top : v0 i_top = false := rfl
  have hv1_bin : binNat v1 = 2 ^ (n - 1) - 1 := by
    exact congrArg Fin.val ((binEquiv n).apply_symm_apply _)
  have hv1_top : v1 i_top = false := by
    rw [← binNat_testBit v1 i_top, hv1_bin]
    exact Nat.testBit_lt_two_pow (by
      have : 0 < 2 ^ (n - 1) := by positivity
      dsimp only [i_top]; omega)
  have hv0_ne_v1 : v0 ≠ v1 := by
    intro h
    have h0 : binNat v0 = 0 := by simp [v0, binNat]
    have h1 : binNat v1 = 2 ^ (n - 1) - 1 := hv1_bin
    have h2 : 4 ≤ 2 ^ (n - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h] at h0; omega
  have hterm_v0 :
      |((f (Function.update v0 i_top true) : ℕ) : ℝ) - ((f v0 : ℕ) : ℝ)| ^ r -
        ((2 ^ (i_top : ℕ) : ℕ) : ℝ) ^ r =
      ((2 ^ (n - 1) : ℝ) - 1) ^ r - (2 ^ (n - 1) : ℝ) ^ r := by
    rw [hf_val, hf_val, binNat_update_true v0 i_top hv0_top]
    have hv0b : binNat v0 = 0 := by simp [v0, binNat]
    rw [hv0b, zero_add]
    have h4top : 4 ∣ 2 ^ (n - 1) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n - 1 by omega)
      rw [hm]; have : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
      rw [this]; exact dvd_mul_right 4 _
    have hsw0 : swapNat (2 ^ n) 0 = 0 := by simp [swapNat]
    have hsw1 : swapNat (2 ^ n) (2 ^ (n - 1)) = 2 ^ (n - 1) - 1 := by
      obtain ⟨q, hq⟩ := h4top
      have hpos : 0 < 2 ^ (n - 1) := by positivity
      unfold swapNat; split_ifs <;> omega
    dsimp only [i_top]
    rw [hsw0, hsw1]
    have h1le : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [abs_nat_sub_eq_of_le (Nat.zero_le _), Nat.sub_zero, Nat.cast_sub h1le]
    push_cast; rfl
  have hterm_v1 :
      |((f (Function.update v1 i_top true) : ℕ) : ℝ) - ((f v1 : ℕ) : ℝ)| ^ r -
        ((2 ^ (i_top : ℕ) : ℕ) : ℝ) ^ r =
      ((2 ^ (n - 1) : ℝ) - 1) ^ r - (2 ^ (n - 1) : ℝ) ^ r := by
    rw [hf_val, hf_val, binNat_update_true v1 i_top hv1_top, hv1_bin]
    have hpow2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      have hsub1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hsub1]
      rw [pow_succ]; ring
    have h4top : 4 ∣ 2 ^ (n - 1) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n - 1 by omega)
      rw [hm]; have : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
      rw [this]; exact dvd_mul_right 4 _
    have h1le : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
    have hsum_top : 2 ^ (n - 1) - 1 + 2 ^ (n - 1) = 2 ^ n - 1 := by omega
    dsimp only [i_top]
    rw [hsum_top]
    have hsw1 : swapNat (2 ^ n) (2 ^ (n - 1) - 1) = 2 ^ (n - 1) := by
      obtain ⟨q, hq⟩ := h4top
      have hpos : 4 ≤ 2 ^ (n - 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      unfold swapNat; split_ifs <;> omega
    have hsw2 : swapNat (2 ^ n) (2 ^ n - 1) = 2 ^ n - 1 := by
      obtain ⟨m, hm⟩ := h4
      have hpos : 4 ≤ 2 ^ n := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      unfold swapNat; split_ifs <;> omega
    rw [hsw1, hsw2]
    have hle_sub : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by omega
    rw [abs_nat_sub_eq_of_le hle_sub]
    have hdiff_nat : 2 ^ n - 1 - 2 ^ (n - 1) = 2 ^ (n - 1) - 1 := by omega
    rw [hdiff_nat, Nat.cast_sub h1le]
    push_cast; rfl
  have hdir_top :
      (∑ x : Vertex n, match x i_top with
        | false => |((f (Function.update x i_top true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r -
            ((2 ^ (i_top : ℕ) : ℕ) : ℝ) ^ r
        | true => 0) ≤
      2 * (((2 ^ (n - 1) : ℝ) - 1) ^ r - (2 ^ (n - 1) : ℝ) ^ r) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hv0_ne_v1.symm, Finset.mem_univ v1⟩)]
    have hrest : (∑ x ∈ (Finset.univ.erase v0).erase v1,
        match x i_top with
        | false => |((f (Function.update x i_top true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r -
            ((2 ^ (i_top : ℕ) : ℕ) : ℝ) ^ r
        | true => 0) ≤ 0 :=
      Finset.sum_nonpos (fun x _ => hdir_ge2_pt i_top hi_top_ge2 x)
    simp only [hv0_top, hv1_top, hterm_v0, hterm_v1]
    linarith
  -- Combine all directions `0`, `1`, `i_top`, and the remaining `i ≥ 2`.
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h0t : i0 ≠ i_top := by intro h; have := congrArg Fin.val h; dsimp only [i0, i_top] at this; omega
  have h1t : i1 ≠ i_top := by intro h; have := congrArg Fin.val h; dsimp only [i1, i_top] at this; omega
  have htotal_le : E_r r (fun x => ((f x : ℕ) : ℝ)) - E_r r (binVal (n := n)) ≤
      (2 ^ (n - 1) : ℝ) * ((3 : ℝ) ^ r - 1) -
      2 * ((2 ^ (n - 1) : ℝ) ^ r - ((2 ^ (n - 1) : ℝ) - 1) ^ r) := by
    rw [hdiff_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h1t.symm, Finset.mem_erase.mpr ⟨h0t.symm, Finset.mem_univ i_top⟩⟩)]
    have hrest : (∑ i ∈ ((Finset.univ.erase i0).erase i1).erase i_top,
        ∑ x : Vertex n, match x i with
          | false => |((f (Function.update x i true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r -
              ((2 ^ (i : ℕ) : ℕ) : ℝ) ^ r
          | true => 0) ≤ 0 := by
      refine Finset.sum_nonpos (fun i hi => ?_)
      have hi0 : i ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      have hi1 : i ≠ i1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have hge2 : 2 ≤ (i : ℕ) := by
        have hne0 : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
        have hne1 : (i : ℕ) ≠ 1 := fun h => hi1 (Fin.ext h)
        omega
      exact Finset.sum_nonpos (fun x _ => hdir_ge2_pt i hge2 x)
    have hcast_pow : ((2 ^ (n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (n - 1) := by push_cast; rfl
    rw [hcast_pow] at hdir0 hdir1
    linarith
  -- Apply MVT to `x ↦ x ^ r` on `[2^(n-1) - 1, 2^(n-1)]`.
  set M : ℝ := (2 : ℝ) ^ (n - 1)
  have hM_ge4 : 4 ≤ M := by
    have h4n : (4 : ℕ) ≤ 2 ^ (n - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    dsimp only [M]
    exact_mod_cast h4n
  have hmvt : r * (M - 1) ^ (r - 1) ≤ M ^ r - (M - 1) ^ r := by
    have hint := intervalIntegral_rpow_pos (a := M - 1) (b := M) (α := r - 1)
      (by linarith) (by linarith) (by linarith)
    have hr1_eq : r - 1 + 1 = r := by ring
    rw [hr1_eq] at hint
    have hcont : ContinuousOn (fun t : ℝ => t ^ (r - 1)) (Set.uIcc (M - 1) M) :=
      ContinuousOn.rpow_const continuousOn_id (fun t ht => by
        rw [Set.uIcc_of_le (by linarith)] at ht; exact Or.inl (by linarith [ht.1]))
    have hmono := intervalIntegral.integral_mono_on (a := M - 1) (b := M) (by linarith)
      (continuousOn_const.intervalIntegrable (μ := MeasureTheory.volume))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume))
      (fun t ht => Real.rpow_le_rpow (by linarith) ht.1 (by linarith))
    rw [intervalIntegral.integral_const, smul_eq_mul, hint] at hmono
    have hlen : M - (M - 1) = 1 := by ring
    rw [hlen, one_mul, le_div_iff₀ (by linarith : 0 < r)] at hmono
    linarith
  -- Show `M * (3^r - 1) < 2 * r * (M - 1) ^ (r - 1)`.
  have hM_half : (2 : ℝ) ^ (n - 2) ≤ M - 1 := by
    have h1 : (2 : ℕ) ^ (n - 1) = 2 ^ (n - 2) + 2 ^ (n - 2) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    have h2 : 2 ≤ 2 ^ (n - 2) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (2 : ℕ) ^ (n - 2) + 1 ≤ 2 ^ (n - 1) := by omega
    have hcast : ((2 ^ (n - 2) + 1 : ℕ) : ℝ) ≤ M := by
      dsimp only [M]; exact_mod_cast h3
    push_cast at hcast; linarith
  have hpow_half : ((2 : ℝ) ^ (n - 2)) ^ (r - 1) ≤ (M - 1) ^ (r - 1) :=
    Real.rpow_le_rpow (by positivity) hM_half (by linarith)
  have hsplit_r : 2 * r * ((2 : ℝ) ^ (n - 2)) ^ (r - 1) =
      M * (r * ((2 : ℝ) ^ (n - 2)) ^ (r - 2)) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
    have hM2 : M = 2 * (2 : ℝ) ^ (n - 2) := by
      dsimp only [M]
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    have hexp : ((2 : ℝ) ^ (n - 2)) ^ (r - 1) = (2 : ℝ) ^ (n - 2) * ((2 : ℝ) ^ (n - 2)) ^ (r - 2) := by
      have : r - 1 = 1 + (r - 2) := by ring
      rw [this, Real.rpow_add h2pos, Real.rpow_one]
    rw [hexp, hM2]; ring
  have hpow_gt : (3 ^ r - 1) / r < ((2 : ℝ) ^ (n - 2)) ^ (r - 2) := by
    have hbase_ge : K ^ (1 / (r - 2)) < (2 : ℝ) ^ (n - 2) := by
      have hceil : K ^ (1 / (r - 2)) ≤ (⌈K ^ (1 / (r - 2))⌉₊ : ℝ) := Nat.le_ceil _
      have hnat_lt : ⌈K ^ (1 / (r - 2))⌉₊ < 2 ^ (n - 2) := by
        have h1 : ⌈K ^ (1 / (r - 2))⌉₊ + 1 ≤ n - 2 := by
          have := le_trans (le_max_right 3 (⌈K ^ (1 / (r - 2))⌉₊ + 3)) hn
          omega
        have h2 : n - 2 < 2 ^ (n - 2) := Nat.lt_two_pow_self
        omega
      have hcast_lt : (⌈K ^ (1 / (r - 2))⌉₊ : ℝ) < (2 : ℝ) ^ (n - 2) := by exact_mod_cast hnat_lt
      linarith
    have hK_lt : K < ((2 : ℝ) ^ (n - 2)) ^ (r - 2) := by
      calc K = (K ^ (1 / (r - 2))) ^ (r - 2) := by
            rw [← Real.rpow_mul (le_of_lt hK_pos), one_div_mul_cancel (by linarith : r - 2 ≠ 0),
              Real.rpow_one]
        _ < ((2 : ℝ) ^ (n - 2)) ^ (r - 2) :=
            Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hK_pos _)) hbase_ge (by linarith)
    have h2r_le1 : (2 : ℝ) ^ (2 - r) ≤ 1 := by
      calc (2 : ℝ) ^ (2 - r) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    have hdiv_le : (3 ^ r - 1) / r ≤ (3 ^ r - 1) / (r * (2 : ℝ) ^ (2 - r)) := by
      apply div_le_div_of_nonneg_left (by linarith) hdenom_pos
      nlinarith
    linarith
  have hfinal : M * (3 ^ r - 1) < 2 * r * (M - 1) ^ (r - 1) := by
    have h1 : 3 ^ r - 1 < r * ((2 : ℝ) ^ (n - 2)) ^ (r - 2) := by
      rwa [div_lt_iff₀ (by linarith : 0 < r), mul_comm] at hpow_gt
    have h2 : M * (3 ^ r - 1) < M * (r * ((2 : ℝ) ^ (n - 2)) ^ (r - 2)) :=
      mul_lt_mul_of_pos_left h1 (by linarith)
    nlinarith
  linarith

end

end HarperCoding
