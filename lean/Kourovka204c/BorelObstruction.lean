import Kourovka204c.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Dvd

namespace Kourovka204c

/-- Retracts of cut groups are cut groups. -/
theorem IsCutGroup.of_retract {G H : Type*} [Group G] [Group H]
    (i : H →* G) (r : G →* H) (hri : ∀ x, r (i x) = x) (hG : IsCutGroup G) :
    IsCutGroup H := by
  intro x y hxy
  have hixy : Subgroup.zpowers (i x) = Subgroup.zpowers (i y) := by
    apply le_antisymm
    · rw [Subgroup.zpowers_le]
      have hx : x ∈ Subgroup.zpowers y := hxy ▸ Subgroup.mem_zpowers x
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← map_zpow, hm]⟩
    · rw [Subgroup.zpowers_le]
      have hy : y ∈ Subgroup.zpowers x := hxy ▸ Subgroup.mem_zpowers y
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← map_zpow, hm]⟩
  rcases hG (i x) (i y) hixy with hpos | hneg
  · left
    obtain ⟨u, hu⟩ := isConj_iff.mp hpos
    refine isConj_iff.mpr ⟨r u, ?_⟩
    have := congrArg r hu
    simpa [map_mul, map_inv, hri] using this
  · right
    obtain ⟨u, hu⟩ := isConj_iff.mp hneg
    refine isConj_iff.mpr ⟨r u, ?_⟩
    have := congrArg r hu
    simpa [map_mul, map_inv, hri] using this

/-! ### The Upper Triangular Borel Subgroup `B_n(F_p) ≤ GL_n(F_p)` -/

/-- Predicate for upper triangular matrices over `ZMod p`. -/
def IsUpperTriangular {n p : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod p)) : Prop :=
  ∀ i j : Fin n, j < i → M i j = 0

lemma isUpperTriangular_one (n p : ℕ) :
    IsUpperTriangular (1 : Matrix (Fin n) (Fin n) (ZMod p)) := by
  intro i j hji
  exact Matrix.one_apply_ne (ne_of_gt hji)

lemma isUpperTriangular_mul {n p : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod p)}
    (hA : IsUpperTriangular A) (hB : IsUpperTriangular B) :
    IsUpperTriangular (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
    rw [hB k j hjk, mul_zero]

/-- Determinant-free proof that the inverse of an invertible upper triangular matrix over
`ZMod p` is upper triangular, via bijectivity on finite flag subspaces. -/
lemma isUpperTriangular_inv {n p : ℕ} [Fact p.Prime]
    (T : (Matrix (Fin n) (Fin n) (ZMod p))ˣ)
    (hT : IsUpperTriangular (T : Matrix (Fin n) (Fin n) (ZMod p))) :
    IsUpperTriangular ((T⁻¹ : (Matrix (Fin n) (Fin n) (ZMod p))ˣ) :
      Matrix (Fin n) (Fin n) (ZMod p)) := by
  set M : Matrix (Fin n) (Fin n) (ZMod p) := (T : Matrix (Fin n) (Fin n) (ZMod p))
  set N : Matrix (Fin n) (Fin n) (ZMod p) :=
    ((T⁻¹ : (Matrix (Fin n) (Fin n) (ZMod p))ˣ) : Matrix (Fin n) (Fin n) (ZMod p))
  have hNM : N * M = 1 := T.inv_mul
  intro i j hji
  let k : ℕ := j.val + 1
  let W := { v : Fin n → ZMod p // ∀ l : Fin n, k ≤ l.val → v l = 0 }
  let f : W → W := fun ⟨v, hv⟩ =>
    ⟨M.mulVec v, fun l hl => by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro m _
      by_cases hml : m < l
      · rw [hT l m hml, zero_mul]
      · have hkm : k ≤ m.val := le_trans hl (not_lt.mp hml)
        rw [hv m hkm, mul_zero]⟩
  have hf_inj : Function.Injective f := by
    intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
    apply Subtype.ext
    have hm : M.mulVec v₁ = M.mulVec v₂ := congrArg Subtype.val hEq
    calc
      v₁ = (1 : Matrix (Fin n) (Fin n) (ZMod p)).mulVec v₁ := (Matrix.one_mulVec v₁).symm
      _ = (N * M).mulVec v₁ := by rw [hNM]
      _ = N.mulVec (M.mulVec v₁) := (Matrix.mulVec_mulVec v₁ N M).symm
      _ = N.mulVec (M.mulVec v₂) := by rw [hm]
      _ = (N * M).mulVec v₂ := Matrix.mulVec_mulVec v₂ N M
      _ = (1 : Matrix (Fin n) (Fin n) (ZMod p)).mulVec v₂ := by rw [hNM]
      _ = v₂ := Matrix.one_mulVec v₂
  have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
  let e_j : Fin n → ZMod p := Pi.single j (1 : ZMod p)
  have he_j : ∀ l : Fin n, k ≤ l.val → e_j l = 0 := fun l hl =>
    Pi.single_eq_of_ne (by intro h; subst h; omega) _
  obtain ⟨⟨u, hu⟩, hfu⟩ := hf_surj ⟨e_j, he_j⟩
  have hMu : M.mulVec u = e_j := congrArg Subtype.val hfu
  have hNe : N.mulVec e_j = u := by
    calc
      N.mulVec e_j = N.mulVec (M.mulVec u) := by rw [hMu]
      _ = (N * M).mulVec u := Matrix.mulVec_mulVec u N M
      _ = (1 : Matrix (Fin n) (Fin n) (ZMod p)).mulVec u := by rw [hNM]
      _ = u := Matrix.one_mulVec u
  have hNij : N i j = (N.mulVec e_j) i := by
    simp only [Matrix.mulVec, dotProduct, e_j]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [Pi.single_eq_of_ne hlj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hNij, hNe]
  exact hu i (Nat.succ_le_of_lt hji)

/-- The upper triangular Borel group `B_n(F_p)` as a subgroup of `GL_n(F_p)`. -/
def BorelSubgroup (n p : ℕ) [Fact p.Prime] : Subgroup (Matrix (Fin n) (Fin n) (ZMod p))ˣ where
  carrier := { T | IsUpperTriangular (T : Matrix (Fin n) (Fin n) (ZMod p)) }
  one_mem' := isUpperTriangular_one n p
  mul_mem' hA hB := isUpperTriangular_mul hA hB
  inv_mem' hT := isUpperTriangular_inv _ hT

lemma borel_diag_ne_zero {n p : ℕ} [Fact p.Prime] (T : BorelSubgroup n p) (i : Fin n) :
    ((T.1 : (Matrix (Fin n) (Fin n) (ZMod p))ˣ) : Matrix (Fin n) (Fin n) (ZMod p)) i i ≠ 0 := by
  set M := ((T.1 : (Matrix (Fin n) (Fin n) (ZMod p))ˣ) : Matrix (Fin n) (Fin n) (ZMod p))
  set N := ((T.1⁻¹ : (Matrix (Fin n) (Fin n) (ZMod p))ˣ) : Matrix (Fin n) (Fin n) (ZMod p))
  have hM : IsUpperTriangular M := T.2
  have hN : IsUpperTriangular N := (BorelSubgroup n p).inv_mem T.2
  have h1 : (M * N) i i = 1 := by
    have hMN : M * N = 1 := T.1.mul_inv
    rw [hMN, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro l _ hli
    rcases lt_or_gt_of_ne hli with hlt | hgt
    · rw [hM i l hlt, zero_mul]
    · rw [hN l i hgt, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### Block Retraction `B_7(F_p) ⇄ B_n(F_p)` for `n ≥ 7` -/

private def restrict7 {n p : ℕ} (hn : 7 ≤ n)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) : Matrix (Fin 7) (Fin 7) (ZMod p) :=
  Matrix.of fun i j => M (Fin.castLE hn i) (Fin.castLE hn j)

private def pad7 {n p : ℕ} (hn : 7 ≤ n)
    (A : Matrix (Fin 7) (Fin 7) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j =>
    if hi : i.val < 7 then
      if hj : j.val < 7 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0

private lemma restrict7_one {n p : ℕ} (hn : 7 ≤ n) :
    restrict7 hn (1 : Matrix (Fin n) (Fin n) (ZMod p)) = 1 := by
  ext i j
  simp [restrict7, Matrix.one_apply, Fin.ext_iff]

private lemma restrict7_mul {n p : ℕ} (hn : 7 ≤ n)
    {A B : Matrix (Fin n) (Fin n) (ZMod p)} (hB : IsUpperTriangular B) :
    restrict7 hn (A * B) = restrict7 hn A * restrict7 hn B := by
  ext i j
  simp only [restrict7, Matrix.of_apply, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hn)))]
  · rw [Finset.sum_map]
    rfl
  · intro k _ hk
    have hk7 : ¬ k.val < 7 := by
      intro hlt
      apply hk
      rw [Finset.mem_map]
      exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hjk : Fin.castLE hn j < k := by
      change j.val < k.val
      omega
    rw [hB k (Fin.castLE hn j) hjk, mul_zero]

private lemma pad7_one {n p : ℕ} (hn : 7 ≤ n) :
    pad7 hn (1 : Matrix (Fin 7) (Fin 7) (ZMod p)) = 1 := by
  ext i j
  by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
  · simp [pad7, hi, hj, Matrix.one_apply, Fin.ext_iff]
  · have hne : i ≠ j := by intro h; subst h; exact hj hi
    simp [pad7, hi, hj, Matrix.one_apply, hne]
  · have hne : i ≠ j := by intro h; subst h; exact hi hj
    simp [pad7, hi, hj, Matrix.one_apply, hne]
  · simp [pad7, hi, hj, Matrix.one_apply]

private lemma pad7_mul {n p : ℕ} (hn : 7 ≤ n)
    (A B : Matrix (Fin 7) (Fin 7) (ZMod p)) :
    pad7 hn (A * B) = pad7 hn A * pad7 hn B := by
  ext i j
  by_cases hi : i.val < 7
  · by_cases hj : j.val < 7
    · simp only [pad7, hi, hj, ↓reduceDIte, Matrix.of_apply, Matrix.mul_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hn)))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp [Fin.castLEEmb, k.isLt]
      · intro k _ hk
        have hk7 : ¬ k.val < 7 := by
          intro hlt
          apply hk
          rw [Finset.mem_map]
          exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hk7]
    · simp only [pad7, hi, hj, ↓reduceDIte, Matrix.of_apply, Matrix.mul_apply]
      symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.val < 7 <;> simp [hk, hj]
  · simp only [pad7, hi, ↓reduceDIte, Matrix.of_apply, Matrix.mul_apply]
    symm
    rw [Finset.sum_eq_single i]
    · by_cases hj : j.val < 7
      · have hne : i ≠ j := by intro h; subst h; exact hi hj
        simp [hi, hj, hne]
      · simp [hi, hj]
    · intro k _ hki
      by_cases hk : k.val < 7
      · simp [hi, hk, hki.symm]
      · simp [hi, hk, hki.symm]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem

private lemma pad7_upper {n p : ℕ} (hn : 7 ≤ n)
    {A : Matrix (Fin 7) (Fin 7) (ZMod p)} (hA : IsUpperTriangular A) :
    IsUpperTriangular (pad7 hn A) := by
  intro i j hji
  by_cases hi : i.val < 7
  · have hj : j.val < 7 := lt_trans hji hi
    simp only [pad7, Matrix.of_apply, hi, hj, ↓reduceDIte]
    exact hA ⟨i.val, hi⟩ ⟨j.val, hj⟩ hji
  · have hne : i ≠ j := ne_of_gt hji
    simp [pad7, hi, hne]

private lemma restrict7_pad7 {n p : ℕ} (hn : 7 ≤ n)
    (A : Matrix (Fin 7) (Fin 7) (ZMod p)) : restrict7 hn (pad7 hn A) = A := by
  ext i j
  simp [restrict7, pad7, i.isLt, j.isLt]

private def proj7 {n p : ℕ} [Fact p.Prime] (hn : 7 ≤ n) :
    BorelSubgroup n p →* BorelSubgroup 7 p where
  toFun T :=
    ⟨⟨restrict7 hn (T.1 : Matrix (Fin n) (Fin n) (ZMod p)),
      restrict7 hn ((T.1⁻¹ : (Matrix (Fin n) (Fin n) (ZMod p))ˣ) :
        Matrix (Fin n) (Fin n) (ZMod p)),
      by
        rw [← restrict7_mul hn ((BorelSubgroup n p).inv_mem T.2), T.1.mul_inv, restrict7_one],
      by
        rw [← restrict7_mul hn T.2, T.1.inv_mul, restrict7_one]⟩,
      fun i j hji => T.2 (Fin.castLE hn i) (Fin.castLE hn j) hji⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact restrict7_one hn
  map_mul' T₁ T₂ := by
    apply Subtype.ext
    apply Units.ext
    exact restrict7_mul hn T₂.2

private def emb7 {n p : ℕ} [Fact p.Prime] (hn : 7 ≤ n) :
    BorelSubgroup 7 p →* BorelSubgroup n p where
  toFun A :=
    ⟨⟨pad7 hn (A.1 : Matrix (Fin 7) (Fin 7) (ZMod p)),
      pad7 hn ((A.1⁻¹ : (Matrix (Fin 7) (Fin 7) (ZMod p))ˣ) :
        Matrix (Fin 7) (Fin 7) (ZMod p)),
      by
        rw [← pad7_mul hn, A.1.mul_inv, pad7_one],
      by
        rw [← pad7_mul hn, A.1.inv_mul, pad7_one]⟩,
      pad7_upper hn A.2⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact pad7_one hn
  map_mul' A₁ A₂ := by
    apply Subtype.ext
    apply Units.ext
    exact pad7_mul hn _ _

private lemma proj7_emb7 {n p : ℕ} [Fact p.Prime] (hn : 7 ≤ n)
    (A : BorelSubgroup 7 p) : proj7 hn (emb7 hn A) = A := by
  apply Subtype.ext
  apply Units.ext
  exact restrict7_pad7 hn _

/-! ### The Sparse `7 × 7` Obstruction Matrix `A_7` -/

/-- The sparse `7 × 7` obstruction matrix `A_7` (0-indexed: `(0,1),(1,3),(2,3),(2,5),(3,4),(4,6),(5,6)`). -/
def A7 (p : ℕ) : Matrix (Fin 7) (Fin 7) (ZMod p) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 1
    | 1, 3 => 1
    | 2, 3 => 1
    | 2, 5 => 1
    | 3, 4 => 1
    | 4, 6 => 1
    | 5, 6 => 1
    | _, _ => 0

private def A7Sq (p : ℕ) : Matrix (Fin 7) (Fin 7) (ZMod p) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 3 => 1
    | 1, 4 => 1
    | 2, 4 => 1
    | 2, 6 => 1
    | 3, 6 => 1
    | _, _ => 0

private def A7Cube (p : ℕ) : Matrix (Fin 7) (Fin 7) (ZMod p) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 4 => 1
    | 1, 6 => 1
    | 2, 6 => 1
    | _, _ => 0

private def A7Pow4 (p : ℕ) : Matrix (Fin 7) (Fin 7) (ZMod p) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 6 => 1
    | _, _ => 0

private lemma A7_upper (p : ℕ) : IsUpperTriangular (A7 p) := by
  intro i j hji
  fin_cases i <;> fin_cases j <;> simp_all [A7]

private lemma A7_sq (p : ℕ) : A7 p ^ 2 = A7Sq p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_succ, A7, A7Sq]

private lemma A7_cube (p : ℕ) : A7 p ^ 3 = A7Cube p := by
  rw [pow_succ, A7_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, A7, A7Sq, A7Cube]

private lemma A7_pow_four (p : ℕ) : A7 p ^ 4 = A7Pow4 p := by
  rw [pow_succ, A7_cube]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, A7, A7Cube, A7Pow4]

private lemma A7_pow_five (p : ℕ) : A7 p ^ 5 = 0 := by
  rw [pow_succ, A7_pow_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, A7, A7Pow4]

private lemma one_add_A7_pow (p k : ℕ) :
    (1 + A7 p) ^ k =
      1 + (k : ZMod p) • A7 p + (Nat.choose k 2 : ZMod p) • A7 p ^ 2 +
        (Nat.choose k 3 : ZMod p) • A7 p ^ 3 + (Nat.choose k 4 : ZMod p) • A7 p ^ 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hmul : ∀ m : ℕ, A7 p ^ m * A7 p = A7 p ^ (m + 1) := fun m =>
      (pow_succ (A7 p) m).symm
    have h2 : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h3 : Nat.choose (k + 1) 3 = Nat.choose k 3 + Nat.choose k 2 := by
      rw [Nat.choose_succ_succ, add_comm]
    have h4 : Nat.choose (k + 1) 4 = Nat.choose k 4 + Nat.choose k 3 := by
      rw [Nat.choose_succ_succ, add_comm]
    have hsq : A7 p * A7 p = A7 p ^ 2 := by rw [sq]
    have h5 : A7 p ^ 5 = 0 := A7_pow_five p
    simp only [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, hsq, hmul, h5,
      A7_pow_five, smul_zero, add_zero, Nat.cast_succ, h2, h3, h4, Nat.cast_add, add_smul,
      one_smul]
    abel

/-- The unipotent witness `u = I_7 + A_7 ∈ B_7(F_p)`. -/
def u7 (p : ℕ) [Fact p.Prime] : BorelSubgroup 7 p :=
  ⟨⟨1 + A7 p, 1 - A7 p + A7 p ^ 2 - A7 p ^ 3 + A7 p ^ 4, by
    have h5 := A7_pow_five p
    calc
      (1 + A7 p) * (1 - A7 p + A7 p ^ 2 - A7 p ^ 3 + A7 p ^ 4) = 1 + A7 p ^ 5 := by
        noncomm_ring
      _ = 1 := by rw [h5, add_zero],
    by
    have h5 := A7_pow_five p
    calc
      (1 - A7 p + A7 p ^ 2 - A7 p ^ 3 + A7 p ^ 4) * (1 + A7 p) = 1 + A7 p ^ 5 := by
        noncomm_ring
      _ = 1 := by rw [h5, add_zero]⟩,
    fun i j hji => by
      simp [isUpperTriangular_one 7 p i j hji, A7_upper p i j hji]⟩

private lemma u7_pow_val {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (((u7 p ^ k).1 : (Matrix (Fin 7) (Fin 7) (ZMod p))ˣ) :
      Matrix (Fin 7) (Fin 7) (ZMod p)) = (1 + A7 p) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change (((u7 p ^ k).1 : (Matrix (Fin 7) (Fin 7) (ZMod p))ˣ) :
      Matrix (Fin 7) (Fin 7) (ZMod p)) * (1 + A7 p) = _
    rw [ih]

private lemma u7_pow_prime {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) : u7 p ^ p = 1 := by
  apply Subtype.ext
  apply Units.ext
  rw [u7_pow_val, one_add_A7_pow]
  have hc2 : (Nat.choose p 2 : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.Prime.dvd_choose_self hp.out (by omega) (by omega))
  have hc3 : (Nat.choose p 3 : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.Prime.dvd_choose_self hp.out (by omega) (by omega))
  have hc4 : (Nat.choose p 4 : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.Prime.dvd_choose_self hp.out (by omega) (by omega))
  simp [ZMod.natCast_self, hc2, hc3, hc4]

private lemma zpowers_u7_eq_sq {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Subgroup.zpowers (u7 p) = Subgroup.zpowers (u7 p ^ 2) := by
  apply le_antisymm
  · rw [Subgroup.zpowers_le]
    have hp_odd : p % 2 = 1 := by
      obtain ⟨t, ht⟩ := hp.out.odd_of_ne_two (by omega)
      omega
    set m : ℕ := (p + 1) / 2
    have h2m : 2 * m = p + 1 := by omega
    refine Subgroup.mem_zpowers_iff.mpr ⟨(m : ℤ), ?_⟩
    rw [zpow_natCast, ← pow_mul, h2m, pow_succ, u7_pow_prime hp5, one_mul]
  · rw [Subgroup.zpowers_le]
    exact Subgroup.mem_zpowers_iff.mpr ⟨(2 : ℤ), by simp⟩

/-- The 8-equation diagonal contradiction forcing `k ≡ 1 (mod p)`. -/
private lemma conj_u7_forces_one {p : ℕ} [Fact p.Prime] {k : ℕ} (hk0 : (k : ZMod p) ≠ 0)
    (hconj : IsConj (u7 p) (u7 p ^ k)) : (k : ZMod p) = 1 := by
  obtain ⟨T, hT⟩ := isConj_iff.mp hconj
  have hmul : T * u7 p = u7 p ^ k * T := by
    calc
      T * u7 p = T * u7 p * T⁻¹ * T := by group
      _ = u7 p ^ k * T := by rw [hT]
  set M : Matrix (Fin 7) (Fin 7) (ZMod p) :=
    ((T.1 : (Matrix (Fin 7) (Fin 7) (ZMod p))ˣ) : Matrix (Fin 7) (Fin 7) (ZMod p))
  have hM : IsUpperTriangular M := T.2
  have hM66 : M 6 6 ≠ 0 := borel_diag_ne_zero T 6
  set c1 : ZMod p := (k : ZMod p)
  set c2 : ZMod p := (Nat.choose k 2 : ZMod p)
  set c3 : ZMod p := (Nat.choose k 3 : ZMod p)
  set c4 : ZMod p := (Nat.choose k 4 : ZMod p)
  set B : Matrix (Fin 7) (Fin 7) (ZMod p) :=
    c1 • A7 p + c2 • A7Sq p + c3 • A7Cube p + c4 • A7Pow4 p
  have hcomm : M * A7 p = B * M := by
    have hmat : M * (1 + A7 p) = (1 + A7 p) ^ k * M := by
      have h := congrArg
        (fun x : BorelSubgroup 7 p =>
          ((x.1 : (Matrix (Fin 7) (Fin 7) (ZMod p))ˣ) :
            Matrix (Fin 7) (Fin 7) (ZMod p))) hmul
      simpa [M, u7, u7_pow_val] using h
    rw [one_add_A7_pow, A7_sq, A7_cube, A7_pow_four] at hmat
    have hpow_eq : (1 : Matrix (Fin 7) (Fin 7) (ZMod p)) + c1 • A7 p + c2 • A7Sq p +
        c3 • A7Cube p + c4 • A7Pow4 p = 1 + B := by
      simp only [B]; abel
    rw [hpow_eq, mul_add, mul_one, add_mul, one_mul] at hmat
    exact add_left_cancel hmat
  have entry : ∀ i j : Fin 7, (M * A7 p) i j = (B * M) i j :=
    fun i j => congrFun (congrFun hcomm i) j
  have hM32 : M 3 2 = 0 := hM 3 2 (by decide)
  have hM42 : M 4 2 = 0 := hM 4 2 (by decide)
  have hM62 : M 6 2 = 0 := hM 6 2 (by decide)
  have hM65 : M 6 5 = 0 := hM 6 5 (by decide)
  have hM54 : M 5 4 = 0 := hM 5 4 (by decide)
  have hM64 : M 6 4 = 0 := hM 6 4 (by decide)
  have hM43 : M 4 3 = 0 := hM 4 3 (by decide)
  have hM53 : M 5 3 = 0 := hM 5 3 (by decide)
  have hM63 : M 6 3 = 0 := hM 6 3 (by decide)
  have hM21 : M 2 1 = 0 := hM 2 1 (by decide)
  -- Equation 1: entry (0, 2) => M 1 2 = 0
  have hM12 : M 1 2 = 0 := by
    have h := entry 0 2
    simp [-mul_eq_zero, Matrix.mul_apply, Fin.sum_univ_succ, B, A7, A7Sq, A7Cube, A7Pow4,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.reduceSucc,
      Finset.sum_const_zero, one_mul, mul_one, Nat.reduceAdd,
      hM32, hM42, hM62] at h
    rcases h with h | h
    · exact absurd h hk0
    · exact h
  -- Equation 2: entry (3, 5) => M 4 5 = 0
  have hM45 : M 4 5 = 0 := by
    have h := entry 3 5
    simp [-mul_eq_zero, Matrix.mul_apply, Fin.sum_univ_succ, B, A7, A7Sq, A7Cube, A7Pow4,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.reduceSucc,
      Finset.sum_const_zero, one_mul, mul_one, Nat.reduceAdd,
      hM32, hM65] at h
    rcases h with h | h
    · exact absurd h hk0
    · exact h
  -- Equation 3: entry (1, 5) => M 3 5 = 0
  have hM35 : M 3 5 = 0 := by
    have h := entry 1 5
    simp [-mul_eq_zero, Matrix.mul_apply, Fin.sum_univ_succ, B, A7, A7Sq, A7Cube, A7Pow4,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.reduceSucc,
      Finset.sum_const_zero, one_mul, mul_one, Nat.reduceAdd,
      hM12, hM45, hM65] at h
    rcases h with h | h
    · exact absurd h hk0
    · exact h
  -- Equation 4: entry (2, 5) => M 2 2 = c1 * M 5 5
  have eq4 : M 2 2 = c1 * M 5 5 := by
    have h := entry 2 5
    simp [-mul_eq_zero, Matrix.mul_apply, Fin.sum_univ_succ, B, A7, A7Sq, A7Cube, A7Pow4,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.reduceSucc,
      Finset.sum_const_zero, one_mul, mul_one, Nat.reduceAdd,
      hM35, hM45, hM65] at h
    exact h
  -- Equation 5: entry (5, 6) => M 5 5 = c1 * M 6 6
  have eq5 : M 5 5 = c1 * M 6 6 := by
    have h := entry 5 6
    simp [-mul_eq_zero, Matrix.mul_apply, Fin.sum_univ_succ, B, A7, A7Sq, A7Cube, A7Pow4,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.reduceSucc,
      Finset.sum_const_zero, one_mul, mul_one, Nat.reduceAdd,
      hM54] at h
    exact h
  -- Equation 6: entry (4, 6) => M 4 4 = c1 * M 6 6
  have eq6 : M 4 4 = c1 * M 6 6 := by
    have h := entry 4 6
    simp [-mul_eq_zero, Matrix.mul_apply, Fin.sum_univ_succ, B, A7, A7Sq, A7Cube, A7Pow4,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.reduceSucc,
      Finset.sum_const_zero, one_mul, mul_one, Nat.reduceAdd,
      hM45] at h
    exact h
  -- Equation 7: entry (3, 4) => M 3 3 = c1 * M 4 4
  have eq7 : M 3 3 = c1 * M 4 4 := by
    have h := entry 3 4
    simp [-mul_eq_zero, Matrix.mul_apply, Fin.sum_univ_succ, B, A7, A7Sq, A7Cube, A7Pow4,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.reduceSucc,
      Finset.sum_const_zero, one_mul, mul_one, Nat.reduceAdd,
      hM64] at h
    exact h
  -- Equation 8: entry (2, 3) => M 2 2 = c1 * M 3 3
  have eq8 : M 2 2 = c1 * M 3 3 := by
    have h := entry 2 3
    simp [-mul_eq_zero, Matrix.mul_apply, Fin.sum_univ_succ, B, A7, A7Sq, A7Cube, A7Pow4,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.reduceSucc,
      Finset.sum_const_zero, one_mul, mul_one, Nat.reduceAdd,
      hM21, hM43, hM53, hM63] at h
    exact h
  -- Combine short path (2→5→6) and long path (2→3→4→6)
  have hA : M 2 2 = c1 ^ 2 * M 6 6 := by rw [eq4, eq5]; ring
  have hB : M 2 2 = c1 ^ 3 * M 6 6 := by rw [eq8, eq7, eq6]; ring
  have hpoly : c1 ^ 2 * (c1 - 1) * M 6 6 = 0 := by
    have hEq : c1 ^ 3 * M 6 6 = c1 ^ 2 * M 6 6 := hB.symm.trans hA
    linear_combination hEq
  have hfactor : c1 ^ 2 * (c1 - 1) = 0 := (mul_eq_zero.mp hpoly).resolve_right hM66
  have hc1_ne : c1 ≠ 0 := by simpa [c1] using hk0
  have hc1_sub : c1 - 1 = 0 := (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero 2 hc1_ne)
  simpa [c1] using sub_eq_zero.mp hc1_sub

/-- Proposition 4 (base case `n = 7`): `B_7(F_p)` is not a cut group for any prime `p ≥ 5`. -/
theorem not_isCutGroup_borel_seven (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ¬ IsCutGroup (BorelSubgroup 7 p) := by
  intro hcut
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2_ne1 : (2 : ZMod p) ≠ 1 := by
    intro h1
    have h0 : (1 : ZMod p) = 0 := by linear_combination h1
    exact one_ne_zero h0
  rcases hcut (u7 p) (u7 p ^ 2) (zpowers_u7_eq_sq hp5) with hpos | hneg
  · exact h2_ne1 (conj_u7_forces_one h2_ne0 hpos)
  · have hinv : (u7 p ^ 2)⁻¹ = u7 p ^ (p - 2) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, show 2 + (p - 2) = p by omega, u7_pow_prime hp5]
    rw [hinv] at hneg
    have hpm2_cast : ((p - 2 : ℕ) : ZMod p) = -(2 : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
    have hpm2_ne0 : ((p - 2 : ℕ) : ZMod p) ≠ 0 := by
      rw [hpm2_cast]
      exact neg_ne_zero.mpr h2_ne0
    have h1 := conj_u7_forces_one hpm2_ne0 hneg
    rw [hpm2_cast] at h1
    have h3 : (3 : ZMod p) = 0 := by linear_combination -h1
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have := Nat.le_of_dvd (by decide) hdvd
    omega

/-- Proposition 4 (general case): for every prime `p ≥ 5` and integer `n ≥ 7`,
`B_n(F_p)` is not a cut group. -/
theorem not_isCutGroup_borel (p n : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hn7 : 7 ≤ n) :
    ¬ IsCutGroup (BorelSubgroup n p) := by
  intro hcut
  exact not_isCutGroup_borel_seven p hp5
    (IsCutGroup.of_retract (emb7 hn7) (proj7 hn7) (proj7_emb7 hn7) hcut)

#print axioms not_isCutGroup_borel_seven
#print axioms not_isCutGroup_borel

end Kourovka204c
