module

public import HarperCoding.Hypercube

public section

namespace HarperCoding

/-- Binary popcount (number of `1`-bits in the binary expansion of `m`). -/
@[expose] def popcount (m : ℕ) : ℕ :=
  if m = 0 then 0 else m % 2 + popcount (m / 2)

lemma popcount_zero : popcount 0 = 0 := by simp [popcount]

lemma popcount_two_mul (q : ℕ) : popcount (2 * q) = popcount q := by
  by_cases hq : q = 0
  · subst hq; simp [popcount]
  · rw [popcount]
    have h2q : 2 * q ≠ 0 := by omega
    simp [h2q, Nat.mul_div_right q (by norm_num : 0 < 2)]

lemma popcount_two_mul_add_one (q : ℕ) : popcount (2 * q + 1) = popcount q + 1 := by
  rw [popcount]
  have hne : 2 * q + 1 ≠ 0 := by omega
  have hmod : (2 * q + 1) % 2 = 1 := by omega
  have hdiv : (2 * q + 1) / 2 = q := by omega
  simp only [hne, ↓reduceIte, hmod, hdiv]
  omega

/-- Hart's sum `g(k) = ∑_{m=0}^{k-1} popcount(m)`, equal to the number of internal edges of `I_k`. -/
@[expose] def hartSum (k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range k, popcount m

lemma hartSum_zero : hartSum 0 = 0 := by simp [hartSum]

lemma hartSum_succ (k : ℕ) : hartSum (k + 1) = hartSum k + popcount k := by
  simp [hartSum, Finset.sum_range_succ]

lemma hartSum_two_mul (k : ℕ) : hartSum (2 * k) = 2 * hartSum k + k := by
  induction k with
  | zero => simp [hartSum]
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, hartSum_succ, hartSum_succ, ih, popcount_two_mul, popcount_two_mul_add_one, hartSum_succ]
    omega

lemma hartSum_two_mul_add_one (k : ℕ) :
    hartSum (2 * k + 1) = hartSum (k + 1) + hartSum k + k := by
  rw [hartSum_succ, hartSum_two_mul, popcount_two_mul, hartSum_succ]
  omega

/-- **Hart's (1976) inequality**: for all `b ≤ a`, `g(a) + g(b) + b ≤ g(a + b)`. -/
lemma hart_ineq (a b : ℕ) (hba : b ≤ a) :
    hartSum a + hartSum b + b ≤ hartSum (a + b) := by
  suffices h : ∀ s a b, a + b = s → b ≤ a → hartSum a + hartSum b + b ≤ hartSum (a + b) from
    h (a + b) a b rfl hba
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hab hba
    by_cases hb0 : b = 0
    · subst hb0; simp [hartSum]
    rcases Nat.even_or_odd a with ⟨x, hx⟩ | ⟨x, hx⟩
    · rcases Nat.even_or_odd b with ⟨y, hy⟩ | ⟨y, hy⟩
      · have ha : a = 2 * x := by omega
        have hb : b = 2 * y := by omega
        subst ha; subst hb
        by_cases hs0 : x + y = 0
        · have hx0 : x = 0 := by omega
          have hy0 : y = 0 := by omega
          subst hx0; subst hy0; simp [hartSum]
        · have hxy : hartSum x + hartSum y + y ≤ hartSum (x + y) :=
            ih (x + y) (by omega) x y rfl (by omega)
          have hsum : 2 * x + 2 * y = 2 * (x + y) := by omega
          rw [hsum, hartSum_two_mul, hartSum_two_mul, hartSum_two_mul]
          omega
      · have ha : a = 2 * x := by omega
        have hb : b = 2 * y + 1 := by omega
        subst ha; subst hb
        have h1 : hartSum x + hartSum (y + 1) + (y + 1) ≤ hartSum (x + (y + 1)) :=
          ih (x + (y + 1)) (by omega) x (y + 1) rfl (by omega)
        have h2 : hartSum x + hartSum y + y ≤ hartSum (x + y) :=
          ih (x + y) (by omega) x y rfl (by omega)
        have hsum : 2 * x + (2 * y + 1) = 2 * (x + y) + 1 := by omega
        have hsum1 : x + (y + 1) = x + y + 1 := by omega
        rw [hsum1] at h1
        rw [hsum, hartSum_two_mul, hartSum_two_mul_add_one, hartSum_two_mul_add_one]
        omega
    · rcases Nat.even_or_odd b with ⟨y, hy⟩ | ⟨y, hy⟩
      · have ha : a = 2 * x + 1 := by omega
        have hb : b = 2 * y := by omega
        subst ha; subst hb
        have h1 : hartSum (x + 1) + hartSum y + y ≤ hartSum ((x + 1) + y) :=
          ih ((x + 1) + y) (by omega) (x + 1) y rfl (by omega)
        have h2 : hartSum x + hartSum y + y ≤ hartSum (x + y) :=
          ih (x + y) (by omega) x y rfl (by omega)
        have hsum : 2 * x + 1 + 2 * y = 2 * (x + y) + 1 := by omega
        have hsum1 : x + 1 + y = x + y + 1 := by omega
        rw [hsum1] at h1
        rw [hsum, hartSum_two_mul_add_one, hartSum_two_mul, hartSum_two_mul_add_one]
        omega
      · have ha : a = 2 * x + 1 := by omega
        have hb : b = 2 * y + 1 := by omega
        subst ha; subst hb
        have hsum : 2 * x + 1 + (2 * y + 1) = 2 * (x + y + 1) := by omega
        rw [hsum, hartSum_two_mul_add_one, hartSum_two_mul_add_one, hartSum_two_mul]
        by_cases heq : y = x
        · rw [heq]
          have h2 : x + x + 1 = 2 * x + 1 := by omega
          rw [h2, hartSum_two_mul_add_one]
          omega
        · have h1 : hartSum (x + 1) + hartSum y + y ≤ hartSum ((x + 1) + y) :=
            ih ((x + 1) + y) (by omega) (x + 1) y rfl (by omega)
          have h2 : hartSum x + hartSum (y + 1) + (y + 1) ≤ hartSum (x + (y + 1)) :=
            ih (x + (y + 1)) (by omega) x (y + 1) rfl (by omega)
          have hs1 : x + 1 + y = x + y + 1 := by omega
          have hs2 : x + (y + 1) = x + y + 1 := by omega
          rw [hs1] at h1; rw [hs2] at h2
          omega

/-- Number of internal edges of `S ⊆ Q_n`. -/
@[expose] def internalEdges {n : ℕ} (S : Finset (Vertex n)) : ℕ :=
  ∑ i : Fin n, ∑ x : Vertex n,
    match x i with
    | false => if x ∈ S ∧ Function.update x i true ∈ S then 1 else 0
    | true => 0

/-- Number of edge-boundary edges `|∂S|` of `S ⊆ Q_n`. -/
@[expose] def boundaryEdges {n : ℕ} (S : Finset (Vertex n)) : ℕ :=
  ∑ i : Fin n, ∑ x : Vertex n,
    match x i with
    | false => if (x ∈ S) ≠ (Function.update x i true ∈ S) then 1 else 0
    | true => 0

/-- Binary initial segment `I_k = {x ∈ Q_n : bin(x) < k}`. -/
@[expose] def binInit (n k : ℕ) : Finset (Vertex n) :=
  Finset.univ.filter (fun x : Vertex n => binNat x < k)

lemma card_binInit (n k : ℕ) (hk : k ≤ 2 ^ n) : (binInit n k).card = k := by
  unfold binInit
  have h : (Finset.univ.filter (fun x : Vertex n => binNat x < k)).card =
      (Finset.univ.filter (fun m : Fin (2 ^ n) => (m : ℕ) < k)).card := by
    refine Finset.card_bij (fun x _ => binEquiv n x)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => (binEquiv n).injective h)
      (fun m hm => ⟨(binEquiv n).symm m,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : binNat ((binEquiv n).symm m) = (m : ℕ) :=
            congrArg Fin.val ((binEquiv n).apply_symm_apply m)
          rw [this]; exact (Finset.mem_filter.mp hm).2⟩,
        (binEquiv n).apply_symm_apply m⟩)
  rw [h]
  have h2 : (Finset.univ.filter (fun m : Fin (2 ^ n) => (m : ℕ) < k)).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun m _ => (m : ℕ))
      (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
  rw [h2, Finset.card_range]

lemma boundary_add_two_internal {n : ℕ} (S : Finset (Vertex n)) :
    boundaryEdges S + 2 * internalEdges S = n * S.card := by
  unfold boundaryEdges internalEdges
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hdir : ∀ i : Fin n,
      (∑ x : Vertex n, match x i with
        | false => if (x ∈ S) ≠ (Function.update x i true ∈ S) then 1 else 0
        | true => 0) +
      2 * (∑ x : Vertex n, match x i with
        | false => if x ∈ S ∧ Function.update x i true ∈ S then 1 else 0
        | true => 0) = S.card := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hpt : ∀ x : Vertex n,
        (match x i with
          | false => if (x ∈ S) ≠ (Function.update x i true ∈ S) then 1 else 0
          | true => 0) +
        2 * (match x i with
          | false => if x ∈ S ∧ Function.update x i true ∈ S then 1 else 0
          | true => 0) =
        (match x i with | false => if x ∈ S then 1 else 0 | true => 0) +
        (match x i with | false => if Function.update x i true ∈ S then 1 else 0 | true => 0) := by
      intro x
      cases x i
      · by_cases h1 : x ∈ S <;> by_cases h2 : Function.update x i true ∈ S <;> simp [h1, h2]
      · simp
    simp_rw [hpt, Finset.sum_add_distrib]
    have hflip :
        (∑ x : Vertex n, match x i with
          | false => if Function.update x i true ∈ S then 1 else 0
          | true => 0) =
        ∑ y : Vertex n, match y i with
          | true => if y ∈ S then 1 else 0
          | false => 0 := by
      rw [← Equiv.sum_comp (flipCoordEquiv i)]
      apply Finset.sum_congr rfl
      intro x _
      simp only [flipCoordEquiv_apply, flipCoord_apply_same]
      cases hx : x i
      · simp
      · simp only [Bool.not_true]
        have : Function.update (flipCoord i x) i true = x := by
          funext k; by_cases hk : k = i <;> simp [flipCoord, hk, hx]
        rw [this]
    rw [hflip, ← Finset.sum_add_distrib]
    have hcomb : ∀ x : Vertex n,
        (match x i with | false => if x ∈ S then 1 else 0 | true => 0) +
        (match x i with | true => if x ∈ S then 1 else 0 | false => 0) =
        if x ∈ S then 1 else 0 := by
      intro x; cases x i <;> simp
    simp_rw [hcomb]
    simp
  simp_rw [hdir]
  simp

/-- Restrict a vertex of `Q_{m+1}` to its first `m` coordinates. -/
@[expose] def dropLast {m : ℕ} (x : Vertex (m + 1)) : Vertex m :=
  fun i => x i.castSucc

/-- Extend a vertex of `Q_m` to `Q_{m+1}` by appending bit `b` at `Fin.last m`. -/
@[expose] def snocVertex {m : ℕ} (x : Vertex m) (b : Bool) : Vertex (m + 1) :=
  Fin.snoc x b

lemma snocVertex_castSucc {m : ℕ} (x : Vertex m) (b : Bool) (i : Fin m) :
    snocVertex x b i.castSucc = x i := by
  simp [snocVertex]

lemma snocVertex_last {m : ℕ} (x : Vertex m) (b : Bool) :
    snocVertex x b (Fin.last m) = b := by
  simp [snocVertex]

lemma snocVertex_dropLast {m : ℕ} (x : Vertex (m + 1)) :
    snocVertex (dropLast x) (x (Fin.last m)) = x := by
  funext i
  refine i.lastCases ?_ (fun j => ?_)
  · exact snocVertex_last _ _
  · exact snocVertex_castSucc _ _ j

lemma snocVertex_update_castSucc {m : ℕ} (x : Vertex m) (b : Bool) (i : Fin m) (c : Bool) :
    Function.update (snocVertex x b) i.castSucc c = snocVertex (Function.update x i c) b := by
  funext k
  refine k.lastCases ?_ (fun j => ?_)
  · simp [snocVertex_last, (Fin.castSucc_ne_last i).symm]
  · by_cases hji : j = i
    · subst hji; simp [snocVertex_castSucc]
    · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_injective m h)
      simp [snocVertex_castSucc, hji, hne]

lemma snocVertex_update_last {m : ℕ} (x : Vertex m) (b c : Bool) :
    Function.update (snocVertex x b) (Fin.last m) c = snocVertex x c := by
  funext k
  refine k.lastCases ?_ (fun j => ?_)
  · simp [snocVertex_last]
  · simp [snocVertex_castSucc, Fin.castSucc_ne_last]

/-- Every subset `S ⊆ Q_n` has at most `hartSum |S|` internal edges. -/
lemma internalEdges_le_hartSum (n : ℕ) (S : Finset (Vertex n)) :
    internalEdges S ≤ hartSum S.card := by
  induction n with
  | zero => simp [internalEdges]
  | succ m ih =>
    let S0 : Finset (Vertex m) := Finset.univ.filter (fun x => snocVertex x false ∈ S)
    let S1 : Finset (Vertex m) := Finset.univ.filter (fun x => snocVertex x true ∈ S)
    have hcard : S.card = S0.card + S1.card := by
      have h0 : S0.card = (S.filter (fun y => y (Fin.last m) = false)).card := by
        refine Finset.card_bij (fun x _ => snocVertex x false)
          (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, snocVertex_last x false⟩)
          (fun x _ y _ h => by
            funext i
            have := congrFun h i.castSucc
            simpa [snocVertex_castSucc] using this)
          (fun y hy => ⟨dropLast y,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hlast := (Finset.mem_filter.mp hy).2
              rw [← hlast, snocVertex_dropLast]
              exact (Finset.mem_filter.mp hy).1⟩,
            by
              have hlast := (Finset.mem_filter.mp hy).2
              rw [← hlast, snocVertex_dropLast]⟩)
      have h1 : S1.card = (S.filter (fun y => y (Fin.last m) = true)).card := by
        refine Finset.card_bij (fun x _ => snocVertex x true)
          (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, snocVertex_last x true⟩)
          (fun x _ y _ h => by
            funext i
            have := congrFun h i.castSucc
            simpa [snocVertex_castSucc] using this)
          (fun y hy => ⟨dropLast y,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hlast := (Finset.mem_filter.mp hy).2
              rw [← hlast, snocVertex_dropLast]
              exact (Finset.mem_filter.mp hy).1⟩,
            by
              have hlast := (Finset.mem_filter.mp hy).2
              rw [← hlast, snocVertex_dropLast]⟩)
      rw [h0, h1]
      have hdisj : Disjoint (S.filter (fun y => y (Fin.last m) = false))
          (S.filter (fun y => y (Fin.last m) = true)) := by
        rw [Finset.disjoint_left]
        intro y hy0 hy1
        have hfalse := (Finset.mem_filter.mp hy0).2
        have htrue := (Finset.mem_filter.mp hy1).2
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext y
      simp only [Finset.mem_union, Finset.mem_filter]
      cases y (Fin.last m) <;> simp
    -- Split `internalEdges S` into `Fin.castSucc` directions and `Fin.last m`.
    have hsplit_sum : ∀ g : Vertex (m + 1) → ℕ,
        (∑ y : Vertex (m + 1), g y) =
        (∑ x : Vertex m, g (snocVertex x false)) + (∑ x : Vertex m, g (snocVertex x true)) := by
      intro g
      let e : Vertex m × Bool ≃ Vertex (m + 1) :=
        { toFun := fun p => snocVertex p.1 p.2
          invFun := fun y => (dropLast y, y (Fin.last m))
          left_inv := fun ⟨x, b⟩ => by
            apply Prod.ext
            · funext i; exact snocVertex_castSucc x b i
            · exact snocVertex_last x b
          right_inv := fun y => snocVertex_dropLast y }
      rw [← Equiv.sum_comp e g, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, Finset.sum_add_distrib]
      omega
    have hint_eq : internalEdges S = internalEdges S0 + internalEdges S1 + (S0 ∩ S1).card := by
      unfold internalEdges
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin m,
          (∑ y : Vertex (m + 1), match y i.castSucc with
            | false => if y ∈ S ∧ Function.update y i.castSucc true ∈ S then 1 else 0
            | true => 0) =
          (∑ x : Vertex m, match x i with
            | false => if x ∈ S0 ∧ Function.update x i true ∈ S0 then 1 else 0
            | true => 0) +
          (∑ x : Vertex m, match x i with
            | false => if x ∈ S1 ∧ Function.update x i true ∈ S1 then 1 else 0
            | true => 0) := by
        intro i
        rw [hsplit_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;>
          simp only [snocVertex_castSucc, snocVertex_update_castSucc, S0, S1, Finset.mem_filter,
            Finset.mem_univ, true_and]
      have hlast :
          (∑ y : Vertex (m + 1), match y (Fin.last m) with
            | false => if y ∈ S ∧ Function.update y (Fin.last m) true ∈ S then 1 else 0
            | true => 0) = (S0 ∩ S1).card := by
        rw [hsplit_sum]
        simp only [snocVertex_last, snocVertex_update_last, Finset.sum_const_zero, add_zero]
        have : (∑ x : Vertex m, if snocVertex x false ∈ S ∧ snocVertex x true ∈ S then 1 else 0) =
            ∑ x : Vertex m, if x ∈ S0 ∩ S1 then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          simp [S0, S1]
        rw [this, Finset.sum_boole]
        simp only [Nat.cast_id]
        congr 1; ext x; simp
      simp_rw [hcast, Finset.sum_add_distrib]
      rw [hlast]
    have h0_le : internalEdges S0 ≤ hartSum S0.card := ih S0
    have h1_le : internalEdges S1 ≤ hartSum S1.card := ih S1
    have hcross0 : (S0 ∩ S1).card ≤ S0.card := Finset.card_le_card Finset.inter_subset_left
    have hcross1 : (S0 ∩ S1).card ≤ S1.card := Finset.card_le_card Finset.inter_subset_right
    rw [hint_eq, hcard]
    by_cases hle : S1.card ≤ S0.card
    · have hhart := hart_ineq S0.card S1.card hle
      omega
    · have hhart := hart_ineq S1.card S0.card (by omega)
      rw [add_comm S1.card S0.card] at hhart
      omega

lemma sum_toNat_eq_popcount_binNat {n : ℕ} (x : Vertex n) :
    (∑ i : Fin n, (x i).toNat) = popcount (binNat x) := by
  induction n with
  | zero => simp [binNat, popcount_zero]
  | succ m ih =>
    -- Split by coordinate 0 (least significant bit!)
    have hbin : binNat x = 2 * binNat (fun j : Fin m => x j.succ) + (x 0).toNat := by
      unfold binNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      have hmul : (∑ j : Fin m, (x j.succ).toNat * (2 ^ (j : ℕ) * 2)) =
          2 * ∑ j : Fin m, (x j.succ).toNat * 2 ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; ring
      rw [hmul, add_comm]
    rw [Fin.sum_univ_succ, ih (fun j : Fin m => x j.succ), hbin]
    cases x 0
    · simp [popcount_two_mul]
    · simp only [Bool.toNat_true, popcount_two_mul_add_one]; omega

/-- The binary initial segment `I_k` achieves exact equality `internalEdges I_k = hartSum k`. -/
lemma internalEdges_binInit (n k : ℕ) (hk : k ≤ 2 ^ n) :
    internalEdges (binInit n k) = hartSum k := by
  unfold internalEdges
  have hflip_dir : ∀ i : Fin n,
      (∑ x : Vertex n, match x i with
        | false => if x ∈ binInit n k ∧ Function.update x i true ∈ binInit n k then 1 else 0
        | true => 0) =
      ∑ y : Vertex n, if y ∈ binInit n k then (y i).toNat else 0 := by
    intro i
    rw [← Equiv.sum_comp (flipCoordEquiv i)]
    apply Finset.sum_congr rfl
    intro x _
    simp only [flipCoordEquiv_apply, flipCoord_apply_same]
    cases hx : x i
    · simp
    · simp only [Bool.not_true, Bool.toNat_true]
      have hfx : flipCoord i x = Function.update x i false := by
        funext j; by_cases hj : j = i <;> simp [flipCoord, hj, hx]
      have hupd : Function.update (flipCoord i x) i true = x := by
        funext j; by_cases hj : j = i <;> simp [flipCoord, hj, hx]
      rw [hupd, hfx]
      by_cases hup : x ∈ binInit n k
      · have hx_in : Function.update x i false ∈ binInit n k := by
          simp only [binInit, Finset.mem_filter, Finset.mem_univ, true_and] at hup ⊢
          have hlow : (Function.update x i false) i = false := by simp
          have hre : Function.update (Function.update x i false) i true = x := by
            funext j; by_cases hj : j = i <;> simp [hj, hx]
          have hadd := binNat_update_true (Function.update x i false) i hlow
          rw [hre] at hadd
          calc binNat (Function.update x i false)
              ≤ binNat (Function.update x i false) + 2 ^ (i : ℕ) := Nat.le_add_right _ _
            _ = binNat x := hadd.symm
            _ < k := hup
        simp [hx_in, hup]
      · simp [hup]
  simp_rw [hflip_dir]
  rw [Finset.sum_comm]
  have hsum_y : (∑ y : Vertex n, ∑ i : Fin n, if y ∈ binInit n k then (y i).toNat else 0) =
      ∑ y ∈ binInit n k, popcount (binNat y) := by
    have hfilt : Finset.univ.filter (fun y : Vertex n => y ∈ binInit n k) = binInit n k := by
      ext y; simp
    have h1 : (∑ y : Vertex n, ∑ i : Fin n, if y ∈ binInit n k then (y i).toNat else 0) =
        ∑ y : Vertex n, if y ∈ binInit n k then ∑ i : Fin n, (y i).toNat else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ∈ binInit n k <;> simp [hy]
    rw [h1, ← Finset.sum_filter, hfilt]
    apply Finset.sum_congr rfl
    intro y _
    exact sum_toNat_eq_popcount_binNat y
  rw [hsum_y]
  unfold hartSum
  refine Finset.sum_bij (fun y _ => binNat y)
    (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
    (fun a _ b _ hab => (binEquiv n).injective (Fin.ext hab))
    (fun m hm => ⟨(binEquiv n).symm ⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hval : binNat ((binEquiv n).symm ⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩) = m :=
          congrArg Fin.val ((binEquiv n).apply_symm_apply _)
        rw [hval]; exact Finset.mem_range.mp hm⟩,
      congrArg Fin.val ((binEquiv n).apply_symm_apply _)⟩)
    (fun _ _ => rfl)

/-- **Harper's edge-isoperimetric inequality on `Q_n`** (`eq:edge-isoperimetry`):
every subset `S ⊆ Q_n` satisfies `|∂(I_{|S|})| ≤ |∂S|`. -/
theorem harper_edge_isoperimetric {n : ℕ} (S : Finset (Vertex n)) :
    boundaryEdges (binInit n S.card) ≤ boundaryEdges S := by
  have hk : S.card ≤ 2 ^ n := by
    calc S.card ≤ Fintype.card (Vertex n) := Finset.card_le_univ S
      _ = 2 ^ n := by simp
  have h1 := boundary_add_two_internal S
  have h2 := boundary_add_two_internal (binInit n S.card)
  rw [card_binInit n S.card hk, internalEdges_binInit n S.card hk] at h2
  have hle := internalEdges_le_hartSum n S
  omega

/-! ### Rearrangement inequality and discrete coarea proof of Lemma 2.2 -/

/-- For any monotone `b : Fin N → ℝ` and any permutation `τ : Equiv.Perm (Fin N)`,
`∑ j, j * b (τ j) ≤ ∑ j, j * b j`. -/
lemma rearrangement_fin {N : ℕ} (b : Fin N → ℝ) (hb : Monotone b) (τ : Equiv.Perm (Fin N)) :
    (∑ j : Fin N, (j : ℝ) * b (τ j)) ≤ ∑ j : Fin N, (j : ℝ) * b j := by
  cases N with
  | zero => simp
  | succ M =>
    -- Expand `b k = b 0 + ∑_{t < M} if t < k then (b (t+1) - b t) else 0`.
    have hexp : ∀ k : Fin (M + 1),
        b k = b 0 + ∑ t : Fin M, if (t : ℕ) < (k : ℕ) then b t.succ - b t.castSucc else 0 := by
      intro k
      induction k using Fin.induction with
      | zero => simp
      | succ m ih =>
        have hstep :
            (∑ t : Fin M, if (t : ℕ) < (m.succ : ℕ) then b t.succ - b t.castSucc else 0) =
            (∑ t : Fin M, if (t : ℕ) < (m.castSucc : ℕ) then b t.succ - b t.castSucc else 0) +
              (b m.succ - b m.castSucc) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
          have hm1 : (m : ℕ) < (m.succ : ℕ) := by simp
          have hm2 : ¬ ((m : ℕ) < (m.castSucc : ℕ)) := by simp
          simp only [hm1, hm2, ↓reduceIte, zero_add]
          have herase :
              (∑ t ∈ Finset.univ.erase m,
                if (t : ℕ) < (m.succ : ℕ) then b t.succ - b t.castSucc else 0) =
              ∑ t ∈ Finset.univ.erase m,
                if (t : ℕ) < (m.castSucc : ℕ) then b t.succ - b t.castSucc else 0 := by
            apply Finset.sum_congr rfl
            intro t ht
            have htm : t ≠ m := Finset.ne_of_mem_erase ht
            have hne : (t : ℕ) ≠ (m : ℕ) := fun h => htm (Fin.ext h)
            have hiff : (t : ℕ) < (m.succ : ℕ) ↔ (t : ℕ) < (m.castSucc : ℕ) := by
              simp only [Fin.val_succ, Fin.val_castSucc]; omega
            simp only [hiff]
          rw [herase]; ring
        rw [hstep]
        linarith
    have hrewrite : ∀ π : Equiv.Perm (Fin (M + 1)),
        (∑ j : Fin (M + 1), (j : ℝ) * b (π j)) =
        b 0 * (∑ j : Fin (M + 1), (j : ℝ)) +
        ∑ t : Fin M, (b t.succ - b t.castSucc) *
          (∑ j : Fin (M + 1), if (t : ℕ) < (π j : ℕ) then (j : ℝ) else 0) := by
      intro π
      simp_rw [hexp (π _), mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
    change (∑ j : Fin (M + 1), (j : ℝ) * b (τ j)) ≤
      ∑ j : Fin (M + 1), (j : ℝ) * b ((Equiv.refl (Fin (M + 1))) j)
    rw [hrewrite τ, hrewrite (Equiv.refl _)]
    refine add_le_add (le_refl _) ?_
    apply Finset.sum_le_sum
    intro t _
    have hdiff_nonneg : 0 ≤ b t.succ - b t.castSucc :=
      sub_nonneg.mpr (hb (Fin.castSucc_le_succ t))
    apply mul_le_mul_of_nonneg_left _ hdiff_nonneg
    set A : Finset (Fin (M + 1)) := Finset.univ.filter (fun j => (t : ℕ) < (τ j : ℕ))
    set B : Finset (Fin (M + 1)) := Finset.univ.filter (fun j => (t : ℕ) < ((Equiv.refl (Fin (M + 1)) j) : ℕ))
    have hcard : A.card = B.card := by
      refine Finset.card_bij (fun j _ => τ j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => τ.injective h)
        (fun k hk => ⟨τ.symm k,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hk).2⟩,
          τ.apply_symm_apply k⟩)
    have hA_eq : (∑ j : Fin (M + 1), if (t : ℕ) < (τ j : ℕ) then (j : ℝ) else 0) =
        ∑ j ∈ A, (j : ℝ) := by rw [Finset.sum_filter]
    have hB_eq : (∑ j : Fin (M + 1), if (t : ℕ) < ((Equiv.refl (Fin (M + 1)) j) : ℕ) then (j : ℝ) else 0) =
        ∑ j ∈ B, (j : ℝ) := by rw [Finset.sum_filter]
    rw [hA_eq, hB_eq]
    have hsplitA : (∑ j ∈ A, (j : ℝ)) = (∑ j ∈ A ∩ B, (j : ℝ)) + ∑ j ∈ A \ B, (j : ℝ) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
      congr 1; ext x; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2]
    have hsplitB : (∑ j ∈ B, (j : ℝ)) = (∑ j ∈ B ∩ A, (j : ℝ)) + ∑ j ∈ B \ A, (j : ℝ) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
      congr 1; ext x; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2]
    have hcard_diff : (A \ B).card = (B \ A).card := by
      have h1 := Finset.card_inter_add_card_sdiff A B
      have h2 := Finset.card_inter_add_card_sdiff B A
      rw [Finset.inter_comm] at h2
      omega
    have hAB_le : (∑ j ∈ A \ B, (j : ℝ)) ≤ ((A \ B).card : ℝ) * (t : ℝ) := by
      calc (∑ j ∈ A \ B, (j : ℝ)) ≤ ∑ _j ∈ A \ B, (t : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            have hnotB : ¬ ((t : ℕ) < (j : ℕ)) := by
              intro hlt
              exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            exact_mod_cast (not_lt.mp hnotB)
        _ = ((A \ B).card : ℝ) * (t : ℝ) := by simp
    have hBA_ge : ((B \ A).card : ℝ) * (t : ℝ) ≤ ∑ j ∈ B \ A, (j : ℝ) := by
      calc ((B \ A).card : ℝ) * (t : ℝ) = ∑ _j ∈ B \ A, (t : ℝ) := by simp
        _ ≤ ∑ j ∈ B \ A, (j : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            have hB : (t : ℕ) < (j : ℕ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
            exact_mod_cast (le_of_lt hB)
    rw [hsplitA, hsplitB, Finset.inter_comm B A, hcard_diff] at *
    linarith

/-- Discrete telescoping identity for `|b q - b p|`. -/
lemma abs_sub_eq_sum_indicator {M : ℕ} (b : Fin (M + 1) → ℝ) (hb : Monotone b)
    (p q : Fin (M + 1)) :
    |b q - b p| =
    ∑ k : Fin M, (b k.succ - b k.castSucc) *
      if ((p : ℕ) ≤ (k : ℕ)) ≠ ((q : ℕ) ≤ (k : ℕ)) then (1 : ℝ) else 0 := by
  have htele : ∀ u v : Fin (M + 1), u ≤ v →
      b v - b u =
      ∑ k : Fin M, (b k.succ - b k.castSucc) *
        if (u : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (v : ℕ) then (1 : ℝ) else 0 := by
    intro u v huv
    -- Prove by induction on v (using `Fin.induction`)!
    induction v using Fin.induction with
    | zero =>
      have hu : u = 0 := Fin.le_zero_iff.mp huv
      subst hu; simp
    | succ m ih =>
      by_cases heq : u = m.succ
      · subst heq
        simp only [sub_self]
        symm
        apply Finset.sum_eq_zero
        intro k _
        have : ¬ ((m.succ : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (m.succ : ℕ)) := by omega
        simp only [this, ↓reduceIte, mul_zero]
      · have hle : u ≤ m.castSucc := by
          have h1 : (u : ℕ) ≤ (m.succ : ℕ) := huv
          have h2 : (u : ℕ) ≠ (m.succ : ℕ) := fun h => heq (Fin.ext h)
          simp only [Fin.val_succ] at h1 h2
          exact Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
        have hstep :
            (∑ k : Fin M, (b k.succ - b k.castSucc) *
              if (u : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (m.succ : ℕ) then (1 : ℝ) else 0) =
            (∑ k : Fin M, (b k.succ - b k.castSucc) *
              if (u : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (m.castSucc : ℕ) then (1 : ℝ) else 0) +
            (b m.succ - b m.castSucc) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
          have hm1 : (u : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < (m.succ : ℕ) := by
            have : (u : ℕ) ≤ (m.castSucc : ℕ) := hle
            simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega
          have ht1 : (if (u : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < (m.succ : ℕ) then (1 : ℝ) else 0) = 1 := by
            simp [hm1]
          have ht2 : (if (u : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < (m.castSucc : ℕ) then (1 : ℝ) else 0) = 0 := by
            simp
          rw [ht1, ht2, mul_one, mul_zero, zero_add]
          have herase :
              (∑ k ∈ Finset.univ.erase m, (b k.succ - b k.castSucc) *
                if (u : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (m.succ : ℕ) then (1 : ℝ) else 0) =
              ∑ k ∈ Finset.univ.erase m, (b k.succ - b k.castSucc) *
                if (u : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (m.castSucc : ℕ) then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro k hk
            have hkm : k ≠ m := Finset.ne_of_mem_erase hk
            have hne : (k : ℕ) ≠ (m : ℕ) := fun h => hkm (Fin.ext h)
            have hiff : ((u : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (m.succ : ℕ)) ↔
                ((u : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (m.castSucc : ℕ)) := by
              simp only [Fin.val_succ, Fin.val_castSucc]; omega
            simp only [hiff]
          rw [herase]; ring
        rw [hstep, ← ih hle]
        ring
  rcases le_total p q with hpq | hqp
  · rw [abs_of_nonneg (sub_nonneg.mpr (hb hpq)), htele p q hpq]
    apply Finset.sum_congr rfl
    intro k _
    have hpq' : (p : ℕ) ≤ (q : ℕ) := hpq
    have hiff : ((p : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (q : ℕ)) ↔
        (((p : ℕ) ≤ (k : ℕ)) ≠ ((q : ℕ) ≤ (k : ℕ))) := by
      by_cases h1 : (p : ℕ) ≤ (k : ℕ) <;> by_cases h2 : (q : ℕ) ≤ (k : ℕ) <;> simp [h1, h2] <;> omega
    simp only [hiff]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hb hqp)), htele q p hqp]
    apply Finset.sum_congr rfl
    intro k _
    have hqp' : (q : ℕ) ≤ (p : ℕ) := hqp
    have hiff : ((q : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (p : ℕ)) ↔
        (((p : ℕ) ≤ (k : ℕ)) ≠ ((q : ℕ) ≤ (k : ℕ))) := by
      by_cases h1 : (p : ℕ) ≤ (k : ℕ) <;> by_cases h2 : (q : ℕ) ≤ (k : ℕ) <;> simp [h1, h2] <;> omega
    simp only [hiff]

/-- Discrete coarea formula for `E1 (b ∘ π)` where `π : Vertex n ≃ Fin (2 ^ n)`. -/
lemma E1_coarea {n : ℕ} (b : Fin (2 ^ n) → ℝ) (hb : Monotone b)
    (π : Vertex n ≃ Fin (2 ^ n)) :
    E1 (fun x => b (π x)) =
    ∑ k : Fin (2 ^ n - 1),
      (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩) *
        (boundaryEdges (Finset.univ.filter (fun x : Vertex n => (π x : ℕ) ≤ (k : ℕ))) : ℝ) := by
  have hpos : 0 < 2 ^ n := by positivity
  set M := 2 ^ n - 1
  have hM : M + 1 = 2 ^ n := by omega
  -- Cast `b` and `π` to `Fin (M + 1)`.
  let e : Fin (2 ^ n) ≃ Fin (M + 1) := finCongr hM.symm
  let b' : Fin (M + 1) → ℝ := b ∘ e.symm
  have hb' : Monotone b' := fun i j hij => hb (by simpa [e] using hij)
  unfold E1 edgeSum
  have hpt : ∀ (i : Fin n) (x : Vertex n),
      (match x i with
        | false => |b (π (Function.update x i true)) - b (π x)|
        | true => 0) =
      ∑ k : Fin M,
        (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩) *
          match x i with
          | false => if ((π x : ℕ) ≤ (k : ℕ)) ≠ ((π (Function.update x i true) : ℕ) ≤ (k : ℕ))
                     then (1 : ℝ) else 0
          | true => 0 := by
    intro i x
    cases x i
    · simp only
      have hsub := abs_sub_eq_sum_indicator b' hb' (e (π x)) (e (π (Function.update x i true)))
      have h1 : b' (e (π (Function.update x i true))) = b (π (Function.update x i true)) := by
        simp [b']
      have h2 : b' (e (π x)) = b (π x) := by simp [b']
      rw [← h1, ← h2, hsub]
      apply Finset.sum_congr rfl
      intro k _
      have hb1 : b' k.succ = b ⟨k.1 + 1, by omega⟩ := rfl
      have hb2 : b' k.castSucc = b ⟨k.1, by omega⟩ := rfl
      simp only [hb1, hb2, e, finCongr_apply, Fin.val_cast]
    · symm; apply Finset.sum_eq_zero; intro k _; simp
  have hrew :
      (∑ i : Fin n, ∑ x : Vertex n,
        match x i with
        | false => |b (π (Function.update x i true)) - b (π x)|
        | true => 0) =
      ∑ i : Fin n, ∑ x : Vertex n, ∑ k : Fin M,
        (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩) *
          match x i with
          | false => if ((π x : ℕ) ≤ (k : ℕ)) ≠ ((π (Function.update x i true) : ℕ) ≤ (k : ℕ))
                     then (1 : ℝ) else 0
          | true => 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => hpt i x
  change (∑ i : Fin n, ∑ x : Vertex n,
        match x i with
        | false => |b (π (Function.update x i true)) - b (π x)|
        | true => 0) = _
  rw [hrew]
  have hcomm2 :
      (∑ i : Fin n, ∑ k : Fin M, ∑ x : Vertex n,
        (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩) *
          match x i with
          | false => if ((π x : ℕ) ≤ (k : ℕ)) ≠ ((π (Function.update x i true) : ℕ) ≤ (k : ℕ))
                     then (1 : ℝ) else 0
          | true => 0) =
      ∑ k : Fin M, (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩) *
        (boundaryEdges (Finset.univ.filter (fun x : Vertex n => (π x : ℕ) ≤ (k : ℕ))) : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    unfold boundaryEdges
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases x i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp
    · simp
  have hinner : ∀ i : Fin n,
      (∑ x : Vertex n, ∑ k : Fin M,
        (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩) *
          match x i with
          | false => if ((π x : ℕ) ≤ (k : ℕ)) ≠ ((π (Function.update x i true) : ℕ) ≤ (k : ℕ))
                     then (1 : ℝ) else 0
          | true => 0) =
      ∑ k : Fin M, ∑ x : Vertex n,
        (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩) *
          match x i with
          | false => if ((π x : ℕ) ≤ (k : ℕ)) ≠ ((π (Function.update x i true) : ℕ) ≤ (k : ℕ))
                     then (1 : ℝ) else 0
          | true => 0 := fun _ => Finset.sum_comm
  -- Apply `hinner` cleanly without `Finset.sum_comm` confusion
  calc (∑ i : Fin n, ∑ x : Vertex n, ∑ k : Fin M,
          (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩) *
            match x i with
            | false => if ((π x : ℕ) ≤ (k : ℕ)) ≠ ((π (Function.update x i true) : ℕ) ≤ (k : ℕ))
                       then (1 : ℝ) else 0
            | true => 0)
      = ∑ i : Fin n, ∑ k : Fin M, ∑ x : Vertex n,
          (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩) *
            match x i with
            | false => if ((π x : ℕ) ≤ (k : ℕ)) ≠ ((π (Function.update x i true) : ℕ) ≤ (k : ℕ))
                       then (1 : ℝ) else 0
            | true => 0 := by
          apply Finset.sum_congr rfl; intro i _; exact hinner i
    _ = _ := hcomm2

lemma V_obj_nonneg {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (f h : Vertex n → ℝ) :
    0 ≤ V_obj t f h := by
  unfold V_obj vertNormSq E1 edgeSum
  have h1 : 0 ≤ ∑ x : Vertex n, (f x - h x) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin n, ∑ x : Vertex n,
      match x i with | false => |h (Function.update x i true) - h x| | true => 0 := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro x _
    cases x i <;> [exact abs_nonneg _; exact le_refl 0]
  exact add_nonneg (mul_nonneg (by norm_num) h1) (mul_nonneg (by linarith) h2)

lemma V_obj_bddBelow {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (f : Vertex n → ℝ) :
    BddBelow (Set.range (V_obj t f)) :=
  ⟨0, by rintro _ ⟨h, rfl⟩; exact V_obj_nonneg t ht f h⟩

/-- **Lemma 2.2 (`arXiv:2612.33646`)**: For every numbering `f` of `Q_n` and every `t > 0`,
`V_t(bin) ≤ V_t(f)`. -/
theorem rearrangement_energy_le_proof (n : ℕ) (_hn : 1 ≤ n)
    (f : Vertex n ≃ Fin (2 ^ n)) (t : ℝ) (ht : 0 < t) :
    V_t t (binVal (n := n)) ≤ V_t t (fun x => ((f x : ℕ) : ℝ)) := by
  unfold V_t
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨h, rfl⟩
  -- Sort the values of `h` into `b : Fin (2 ^ n) → ℝ` with `Monotone b`.
  let v : Fin (2 ^ n) → ℝ := h ∘ (binEquiv n).symm
  let σ : Equiv.Perm (Fin (2 ^ n)) := Tuple.sort v
  let b : Fin (2 ^ n) → ℝ := v ∘ σ
  have hb : Monotone b := Tuple.monotone_sort v
  let π : Vertex n ≃ Fin (2 ^ n) := (binEquiv n).trans σ.symm
  have hh_eq : h = fun x => b (π x) := by
    funext x
    simp [b, π, v]
  let hstar : Vertex n → ℝ := fun x => b (binEquiv n x)
  have hle_V : sInf (Set.range (V_obj t binVal)) ≤ V_obj t binVal hstar :=
    csInf_le (V_obj_bddBelow t (le_of_lt ht) binVal) ⟨hstar, rfl⟩
  refine le_trans hle_V ?_
  unfold V_obj
  -- Part 1: `vertNormSq (binVal - hstar) ≤ vertNormSq (f - h)` via rearrangement inequality.
  have hL2 : vertNormSq (fun x => binVal x - hstar x) ≤
      vertNormSq (fun x => ((f x : ℕ) : ℝ) - h x) := by
    have hexp : ∀ u w : Vertex n → ℝ,
        vertNormSq (fun x => u x - w x) = vertNormSq u + vertNormSq w - 2 * vertIP u w := by
      intro u w
      unfold vertNormSq vertIP
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hexp, hexp]
    have hnorm_f : vertNormSq (fun x => ((f x : ℕ) : ℝ)) = vertNormSq (binVal (n := n)) := by
      unfold vertNormSq
      have h1 : (∑ x : Vertex n, ((f x : ℕ) : ℝ) ^ 2) = ∑ j : Fin (2 ^ n), ((j : ℕ) : ℝ) ^ 2 :=
        Equiv.sum_comp f (fun j : Fin (2 ^ n) => ((j : ℕ) : ℝ) ^ 2)
      have h2 : (∑ x : Vertex n, (binVal x) ^ 2) = ∑ j : Fin (2 ^ n), ((j : ℕ) : ℝ) ^ 2 :=
        Equiv.sum_comp (binEquiv n) (fun j : Fin (2 ^ n) => ((j : ℕ) : ℝ) ^ 2)
      rw [h1, h2]
    have hnorm_h : vertNormSq h = vertNormSq hstar := by
      unfold vertNormSq
      rw [hh_eq]
      have h1 : (∑ x : Vertex n, (b (π x)) ^ 2) = ∑ j : Fin (2 ^ n), (b j) ^ 2 :=
        Equiv.sum_comp π (fun j => (b j) ^ 2)
      have h2 : (∑ x : Vertex n, (hstar x) ^ 2) = ∑ j : Fin (2 ^ n), (b j) ^ 2 :=
        Equiv.sum_comp (binEquiv n) (fun j => (b j) ^ 2)
      rw [h1, h2]
    have hip : vertIP (fun x => ((f x : ℕ) : ℝ)) h ≤ vertIP binVal hstar := by
      unfold vertIP
      rw [hh_eq]
      have h1 : (∑ x : Vertex n, ((f x : ℕ) : ℝ) * b (π x)) =
          ∑ j : Fin (2 ^ n), (j : ℝ) * b ((f.symm.trans π) j) := by
        refine (Equiv.sum_comp f.symm (fun x => ((f x : ℕ) : ℝ) * b (π x))).symm.trans ?_
        apply Finset.sum_congr rfl; intro j _; simp
      have h2 : (∑ x : Vertex n, binVal x * hstar x) =
          ∑ j : Fin (2 ^ n), (j : ℝ) * b j := by
        refine (Equiv.sum_comp (binEquiv n).symm (fun x => binVal x * hstar x)).symm.trans ?_
        apply Finset.sum_congr rfl
        intro j _
        have hj : binVal ((binEquiv n).symm j) = (j : ℝ) := by
          unfold binVal
          exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Fin.val ((binEquiv n).apply_symm_apply j))
        simp [hstar, hj]
      rw [h1, h2]
      exact rearrangement_fin b hb (f.symm.trans π)
    linarith
  -- Part 2: `E1 hstar ≤ E1 h` via discrete coarea + Harper edge-isoperimetry.
  have hE1 : E1 hstar ≤ E1 h := by
    rw [hh_eq]
    change E1 (fun x => b (binEquiv n x)) ≤ E1 (fun x => b (π x))
    rw [E1_coarea b hb (binEquiv n), E1_coarea b hb π]
    apply Finset.sum_le_sum
    intro k _
    have hdiff : 0 ≤ b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩ :=
      sub_nonneg.mpr (hb (Fin.mk_le_mk.mpr (by omega)))
    apply mul_le_mul_of_nonneg_left _ hdiff
    set S : Finset (Vertex n) := Finset.univ.filter (fun x : Vertex n => (π x : ℕ) ≤ (k : ℕ))
    have hS_card : S.card = k.1 + 1 := by
      have h1 : S.card = (Finset.univ.filter (fun j : Fin (2 ^ n) => (j : ℕ) ≤ (k : ℕ))).card := by
        refine Finset.card_bij (fun x _ => π x)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h => π.injective h)
          (fun j hj => ⟨π.symm j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hj).2⟩,
            π.apply_symm_apply j⟩)
      rw [h1]
      have h2 : (Finset.univ.filter (fun j : Fin (2 ^ n) => (j : ℕ) ≤ (k : ℕ))).card =
          (Finset.range (k.1 + 1)).card := by
        refine Finset.card_bij (fun j _ => (j : ℕ))
          (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩,
            rfl⟩)
      rw [h2, Finset.card_range]
    have hbin_eq : Finset.univ.filter (fun x : Vertex n => ((binEquiv n x : ℕ)) ≤ (k : ℕ)) =
        binInit n S.card := by
      rw [hS_card]
      ext x
      simp only [binInit, Finset.mem_filter, Finset.mem_univ, true_and]
      change binNat x ≤ k.1 ↔ binNat x < k.1 + 1
      omega
    rw [hbin_eq]
    exact_mod_cast harper_edge_isoperimetric S
  nlinarith

end HarperCoding
