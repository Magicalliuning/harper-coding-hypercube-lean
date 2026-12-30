module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

public section

namespace HarperCoding

/-- **Theorem 1.1 (`arXiv:2612.33646`)**: Let `n ≥ 1` and `1 < r < 2`. Every numbering
`f : (Fin n → Bool) ≃ Fin (2 ^ n)` of the `n`-dimensional hypercube `Q_n` satisfies
`E_r(bin) ≤ E_r(f)`, with equality if and only if `f` is obtained from the binary numbering `bin`
by permuting the coordinates and complementing a subset of them. -/
theorem harper_coding_main (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr1 : 1 < r) (hr2 : r < 2)
    (f : (Fin n → Bool) ≃ Fin (2 ^ n)) :
    (∑ i : Fin n, ∑ x : Fin n → Bool,
      match x i with
      | false =>
        |((∑ j : Fin n, (Function.update x i true j).toNat * 2 ^ (j : ℕ) : ℕ) : ℝ) -
          ((∑ j : Fin n, (x j).toNat * 2 ^ (j : ℕ) : ℕ) : ℝ)| ^ r
      | true => 0) ≤
    (∑ i : Fin n, ∑ x : Fin n → Bool,
      match x i with
      | false => |((f (Function.update x i true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r
      | true => 0) ∧
    ((∑ i : Fin n, ∑ x : Fin n → Bool,
      match x i with
      | false => |((f (Function.update x i true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r
      | true => 0) =
     (∑ i : Fin n, ∑ x : Fin n → Bool,
      match x i with
      | false =>
        |((∑ j : Fin n, (Function.update x i true j).toNat * 2 ^ (j : ℕ) : ℕ) : ℝ) -
          ((∑ j : Fin n, (x j).toNat * 2 ^ (j : ℕ) : ℕ) : ℝ)| ^ r
      | true => 0) ↔
     ∃ (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool), ∀ x : Fin n → Bool,
       (f x : ℕ) = ∑ i : Fin n, (bne (x (σ i)) (c i)).toNat * 2 ^ (i : ℕ)) := by
  sorry

/-- **Section 2 (`r = 2` optimality and uniqueness, `arXiv:2612.33646`)**: For every `n ≥ 1` and
every numbering `f : (Fin n → Bool) ≃ Fin (2 ^ n)` of `Q_n`, `E_2(bin) ≤ E_2(f)`, with equality if
and only if `f` is obtained from `bin` by permuting and complementing coordinates. -/
theorem harper_coding_r_eq_two (n : ℕ) (hn : 1 ≤ n)
    (f : (Fin n → Bool) ≃ Fin (2 ^ n)) :
    (∑ i : Fin n, ∑ x : Fin n → Bool,
      match x i with
      | false =>
        (((∑ j : Fin n, (Function.update x i true j).toNat * 2 ^ (j : ℕ) : ℕ) : ℝ) -
          ((∑ j : Fin n, (x j).toNat * 2 ^ (j : ℕ) : ℕ) : ℝ)) ^ 2
      | true => 0) ≤
    (∑ i : Fin n, ∑ x : Fin n → Bool,
      match x i with
      | false => (((f (Function.update x i true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)) ^ 2
      | true => 0) ∧
    ((∑ i : Fin n, ∑ x : Fin n → Bool,
      match x i with
      | false => (((f (Function.update x i true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)) ^ 2
      | true => 0) =
     (∑ i : Fin n, ∑ x : Fin n → Bool,
      match x i with
      | false =>
        (((∑ j : Fin n, (Function.update x i true j).toNat * 2 ^ (j : ℕ) : ℕ) : ℝ) -
          ((∑ j : Fin n, (x j).toNat * 2 ^ (j : ℕ) : ℕ) : ℝ)) ^ 2
      | true => 0) ↔
     ∃ (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool), ∀ x : Fin n → Bool,
       (f x : ℕ) = ∑ i : Fin n, (bne (x (σ i)) (c i)).toNat * 2 ^ (i : ℕ)) := by
  sorry

/-- **Proposition 2.1 (`arXiv:2612.33646`)**: For every `f : (Fin n → Bool) → ℝ` and `t > 0`,
`V_t(f) ≤ H_t(f)`, with equality for every affine function `f`, and when `t ≥ E_∞(f)`, equality
holds only for affine `f`. Here `Φ_t(a) = 2 |a| min(|a|, t) - (min(|a|, t))^2`. -/
theorem energy_comparison (n : ℕ) (hn : 1 ≤ n) (f : (Fin n → Bool) → ℝ) (t : ℝ) (ht : 0 < t) :
    sInf (Set.range fun h : (Fin n → Bool) → ℝ =>
      2 * ∑ x : Fin n → Bool, (f x - h x) ^ 2 +
      2 * t * ∑ i : Fin n, ∑ x : Fin n → Bool,
        match x i with
        | false => |h (Function.update x i true) - h x|
        | true => 0) ≤
    (∑ i : Fin n, ∑ x : Fin n → Bool,
      match x i with
      | false =>
        2 * |f (Function.update x i true) - f x| *
            min |f (Function.update x i true) - f x| t -
          (min |f (Function.update x i true) - f x| t) ^ 2
      | true => 0) ∧
    ((∃ (c : ℝ) (a : Fin n → ℝ),
        ∀ x : Fin n → Bool, f x = c + ∑ i : Fin n, a i * ((x i).toNat : ℝ)) →
      sInf (Set.range fun h : (Fin n → Bool) → ℝ =>
        2 * ∑ x : Fin n → Bool, (f x - h x) ^ 2 +
        2 * t * ∑ i : Fin n, ∑ x : Fin n → Bool,
          match x i with
          | false => |h (Function.update x i true) - h x|
          | true => 0) =
      (∑ i : Fin n, ∑ x : Fin n → Bool,
        match x i with
        | false =>
          2 * |f (Function.update x i true) - f x| *
              min |f (Function.update x i true) - f x| t -
            (min |f (Function.update x i true) - f x| t) ^ 2
        | true => 0)) ∧
    ((∀ (i : Fin n) (x : Fin n → Bool), x i = false →
        |f (Function.update x i true) - f x| ≤ t) →
      sInf (Set.range fun h : (Fin n → Bool) → ℝ =>
        2 * ∑ x : Fin n → Bool, (f x - h x) ^ 2 +
        2 * t * ∑ i : Fin n, ∑ x : Fin n → Bool,
          match x i with
          | false => |h (Function.update x i true) - h x|
          | true => 0) =
      (∑ i : Fin n, ∑ x : Fin n → Bool,
        match x i with
        | false =>
          2 * |f (Function.update x i true) - f x| *
              min |f (Function.update x i true) - f x| t -
            (min |f (Function.update x i true) - f x| t) ^ 2
        | true => 0) →
      ∃ (c : ℝ) (a : Fin n → ℝ),
        ∀ x : Fin n → Bool, f x = c + ∑ i : Fin n, a i * ((x i).toNat : ℝ)) := by
  sorry

/-- **Lemma 2.2 (`arXiv:2612.33646`)**: For every numbering `f : (Fin n → Bool) ≃ Fin (2 ^ n)`
of `Q_n` and every `t > 0`, `V_t(bin) ≤ V_t(f)`. -/
theorem rearrangement_energy_le (n : ℕ) (hn : 1 ≤ n)
    (f : (Fin n → Bool) ≃ Fin (2 ^ n)) (t : ℝ) (ht : 0 < t) :
    sInf (Set.range fun h : (Fin n → Bool) → ℝ =>
      2 * ∑ x : Fin n → Bool,
        (((∑ j : Fin n, (x j).toNat * 2 ^ (j : ℕ) : ℕ) : ℝ) - h x) ^ 2 +
      2 * t * ∑ i : Fin n, ∑ x : Fin n → Bool,
        match x i with
        | false => |h (Function.update x i true) - h x|
        | true => 0) ≤
    sInf (Set.range fun h : (Fin n → Bool) → ℝ =>
      2 * ∑ x : Fin n → Bool, (((f x : ℕ) : ℝ) - h x) ^ 2 +
      2 * t * ∑ i : Fin n, ∑ x : Fin n → Bool,
        match x i with
        | false => |h (Function.update x i true) - h x|
        | true => 0) := by
  sorry

/-- **Lemma 3.1 (`arXiv:2612.33646`)**: For every edge function `q` on `Q_n`, there exists
`p ∈ q + ker D*` such that `‖p‖_∞ ≤ ‖q‖_∞` and `2 ‖p‖_2^2 ≤ ‖D* q‖_2^2`. -/
theorem cycle_space_projection_bound (n : ℕ) (hn : 1 ≤ n)
    (q : Fin n → (Fin n → Bool) → ℝ) :
    ∃ p : Fin n → (Fin n → Bool) → ℝ,
      (∀ x : Fin n → Bool,
        (∑ i : Fin n, match x i with
          | true => p i (Function.update x i false)
          | false => -p i x) =
        (∑ i : Fin n, match x i with
          | true => q i (Function.update x i false)
          | false => -q i x)) ∧
      (∀ M : ℝ, (∀ (j : Fin n) (y : Fin n → Bool), y j = false → |q j y| ≤ M) →
        ∀ (i : Fin n) (x : Fin n → Bool), x i = false → |p i x| ≤ M) ∧
      2 * (∑ i : Fin n, ∑ x : Fin n → Bool,
            match x i with
            | false => (p i x) ^ 2
            | true => 0) ≤
      ∑ x : Fin n → Bool,
        (∑ i : Fin n, match x i with
          | true => q i (Function.update x i false)
          | false => -q i x) ^ 2 := by
  sorry

/-- **Section 4 Example (`arXiv:2612.33646`)**: For every `r > 2`, there exists `N₀ ≥ 3` such that
for all `n ≥ N₀`, the binary numbering does not minimize `E_r` on `Q_n`: there exists a numbering
`f` with `E_r(f) < E_r(bin)`. -/
theorem binary_not_optimal_for_r_gt_two (r : ℝ) (hr : 2 < r) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ f : (Fin n → Bool) ≃ Fin (2 ^ n),
        (∑ i : Fin n, ∑ x : Fin n → Bool,
          match x i with
          | false => |((f (Function.update x i true) : ℕ) : ℝ) - ((f x : ℕ) : ℝ)| ^ r
          | true => 0) <
        (∑ i : Fin n, ∑ x : Fin n → Bool,
          match x i with
          | false =>
            |((∑ j : Fin n, (Function.update x i true j).toNat * 2 ^ (j : ℕ) : ℕ) : ℝ) -
              ((∑ j : Fin n, (x j).toNat * 2 ^ (j : ℕ) : ℕ) : ℝ)| ^ r
          | true => 0) := by
  sorry

end HarperCoding
