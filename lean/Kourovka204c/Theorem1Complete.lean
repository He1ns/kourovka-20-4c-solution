import Kourovka204c.MainTheorem

namespace Kourovka204c

namespace AffineWreath

variable {p : ℕ} [hp : Fact p.Prime] {r : (ZMod p)ˣ}

/-! ### Necessity for Cut and Rationality via the Central Scalar Generator `t₂` -/

private lemma c_eq_of_isConj {x y : AffineWreath p r} (h : IsConj x y) : x.c = y.c := by
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  have hc := congrArg AffineWreath.c hu
  simp only [mul_c, inv_c] at hc
  calc
    x.c = u.c + x.c + -u.c := by ring
    _ = y.c := hc

private lemma pow_t2_gen (k : ℕ) :
    (⟨0, 0, 0, 1⟩ : AffineWreath p r) ^ k = ⟨0, 0, 0, (k : ZMod (p - 1))⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext
    · simp [act_zero_vec]
    · simp
    · simp
    · simp [Nat.cast_succ]

private lemma zpowers_t2_eq_pow {k : ℕ} (hk : Nat.Coprime k (p - 1)) :
    Subgroup.zpowers (⟨0, 0, 0, 1⟩ : AffineWreath p r) =
      Subgroup.zpowers ((⟨0, 0, 0, 1⟩ : AffineWreath p r) ^ k) := by
  set g : AffineWreath p r := ⟨0, 0, 0, 1⟩
  apply le_antisymm
  · rw [Subgroup.zpowers_le]
    have hu : IsUnit (k : ZMod (p - 1)) := (ZMod.isUnit_iff_coprime k (p - 1)).mpr hk
    let m : ℕ := ((hu.unit⁻¹ : (ZMod (p - 1))ˣ) : ZMod (p - 1)).val
    have hkm : ((k * m : ℕ) : ZMod (p - 1)) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      simpa using hu.unit.mul_inv
    refine Subgroup.mem_zpowers_iff.mpr ⟨(m : ℤ), ?_⟩
    rw [zpow_natCast, ← pow_mul, pow_t2_gen, hkm]
  · rw [Subgroup.zpowers_le]
    exact Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), by simp⟩

/-- Necessity of Theorem 1 (cut): if `G_p` is a cut group, then `p ∈ {2, 3, 5, 7}`. -/
theorem prime_mem_of_isCutGroup (hcut : IsCutGroup (AffineWreath p r)) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  by_contra hnot
  have hp11 : 11 ≤ p := by
    by_contra hlt
    push_neg at hlt
    have hp' : Nat.Prime p := hp.out
    interval_cases p <;> simp_all <;> norm_num at hp'
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    have hodd := hp.out.odd_of_ne_two hne2
    obtain ⟨t, ht⟩ := hodd
    omega
  set n : ℕ := (p - 1) / 2
  have h2n : p - 1 = 2 * n := by omega
  have hn5 : 5 ≤ n := by omega
  have hex : ∃ k : ℕ, Nat.Coprime k (p - 1) ∧ 2 ≤ k ∧ k + 2 ≤ p - 1 := by
    by_cases hneven : n % 2 = 0
    · refine ⟨n - 1, ?_, by omega, by omega⟩
      rw [h2n]
      have hk2 : Nat.Coprime (n - 1) 2 := by
        rw [Nat.coprime_two_right]
        exact Nat.odd_iff.mpr (by omega)
      have hkn : Nat.Coprime (n - 1) n := by
        have h1 : n = (n - 1) + 1 := by omega
        rw [h1]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n - 1))
      exact hk2.mul_right hkn
    · refine ⟨n - 2, ?_, by omega, by omega⟩
      rw [h2n]
      have hk2 : Nat.Coprime (n - 2) 2 := by
        rw [Nat.coprime_two_right]
        exact Nat.odd_iff.mpr (by omega)
      have hkn : Nat.Coprime (n - 2) n := by
        have h2 : n = (n - 2) + 2 := by omega
        rw [h2]
        exact Nat.coprime_self_add_right.mpr hk2
      exact hk2.mul_right hkn
  obtain ⟨k, hk_cop, hk_lo, hk_hi⟩ := hex
  set g : AffineWreath p r := ⟨0, 0, 0, 1⟩
  have hres := hcut g (g ^ k) (zpowers_t2_eq_pow hk_cop)
  rcases hres with hpos | hneg
  · have hc := c_eq_of_isConj hpos
    rw [pow_t2_gen] at hc
    change (1 : ZMod (p - 1)) = (k : ZMod (p - 1)) at hc
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt (by omega : k < p - 1),
      show (1 : ZMod (p - 1)).val = 1 from by
        simpa using ZMod.val_natCast_of_lt (n := p - 1) (a := 1)
          (by omega : 1 < p - 1)] at hv
    omega
  · have hc := c_eq_of_isConj hneg
    rw [inv_c, pow_t2_gen] at hc
    change (1 : ZMod (p - 1)) = -(k : ZMod (p - 1)) at hc
    have hzero : ((k + 1 : ℕ) : ZMod (p - 1)) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, hc, add_neg_cancel]
    have hdvd : (p - 1) ∣ (k + 1) := (ZMod.natCast_eq_zero_iff (k + 1) (p - 1)).mp hzero
    have hle : p - 1 ≤ k + 1 := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Necessity of Theorem 1 (rational): if `G_p` is rational, then `p ∈ {2, 3}`. -/
theorem prime_two_or_three_of_isRationalGroup (hrat : IsRationalGroup (AffineWreath p r)) :
    p = 2 ∨ p = 3 := by
  by_contra hnot
  have hp5 : 5 ≤ p := by
    by_contra hlt
    push_neg at hlt
    have hp' : Nat.Prime p := hp.out
    interval_cases p <;> simp_all <;> norm_num at hp'
  set k : ℕ := p - 2
  have hk_cop : Nat.Coprime k (p - 1) := by
    have h1 : p - 1 = k + 1 := by omega
    rw [h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  set g : AffineWreath p r := ⟨0, 0, 0, 1⟩
  have hpos := hrat g (g ^ k) (zpowers_t2_eq_pow hk_cop)
  have hc := c_eq_of_isConj hpos
  rw [pow_t2_gen] at hc
  change (1 : ZMod (p - 1)) = (k : ZMod (p - 1)) at hc
  have hv := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt (by omega : k < p - 1),
    show (1 : ZMod (p - 1)).val = 1 from by
      simpa using ZMod.val_natCast_of_lt (n := p - 1) (a := 1)
        (by omega : 1 < p - 1)] at hv
  omega

private lemma nsmul_eq_self_of_dvd {M : Type*} [AddCommGroup M] {x : M} {k : ℕ}
    (h : (addOrderOf x : ℤ) ∣ ((k : ℤ) - 1)) : k • x = x := by
  obtain ⟨m, hm⟩ := h
  have hk : (k : ℤ) = (addOrderOf x : ℤ) * m + 1 := by omega
  rw [← natCast_zsmul, hk, add_zsmul, one_zsmul, mul_comm (addOrderOf x : ℤ) m, mul_zsmul,
    natCast_zsmul, addOrderOf_nsmul_eq_zero, zsmul_zero, zero_add]

private lemma isRat_case1 (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    {g₀ : AffineWreath p r} (ha0 : g₀.a = 0) (hb0 : g₀.b = 0) (hc0 : g₀.c = 0)
    {k : ℕ} (hk : Nat.Coprime k (orderOf g₀)) : IsConj g₀ (g₀ ^ k) := by
  by_cases hv0 : g₀.v = 0
  · have hg1 : g₀ = 1 := by ext <;> simp [hv0, ha0, hb0, hc0]
    rw [hg1, one_pow]
  · have hp_dvd : p ∣ orderOf g₀ := by
      have hpow1 : g₀ ^ orderOf g₀ = 1 := pow_orderOf_eq_one g₀
      rw [pow_mem_P g₀ hb0 hc0 (orderOf g₀)] at hpow1
      have hv : ∃ i, g₀.v i ≠ 0 := by
        by_contra h; push_neg at h; exact hv0 (funext h)
      obtain ⟨i, hi⟩ := hv
      have hvi := congrArg (fun x : AffineWreath p r => x.v i) hpow1
      simp only [one_v, Pi.zero_apply, ha0, mul_zero, sub_zero, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at hvi
      exact (ZMod.natCast_eq_zero_iff (orderOf g₀) p).mp ((mul_eq_zero.mp hvi).resolve_right hi)
    have hk_p : Nat.Coprime k p := hk.coprime_dvd_right hp_dvd
    have hk_ne : (k : ZMod p) ≠ 0 := by
      intro h0
      have hgcd : p ∣ Nat.gcd k p := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff k p).mp h0) dvd_rfl
      rw [hk_p.gcd_eq_one] at hgcd
      exact absurd (Nat.le_of_dvd one_pos hgcd) (not_le_of_gt hp.out.one_lt)
    obtain ⟨d, hd⟩ := hprim (Units.mk0 (k : ZMod p) hk_ne)
    refine isConj_iff.mpr ⟨⟨0, 0, 0, d⟩, ?_⟩
    rw [conj_t2, pow_mem_P g₀ hb0 hc0 k]
    ext i
    · simp [hd, ha0]
    · simp [ha0]
    · simp [hb0]
    · simp [hc0]

private lemma isRat_case2 (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    {g₀ : AffineWreath p r} (ha0 : g₀.a ≠ 0) (hb0 : g₀.b = 0) (hc0 : g₀.c = 0)
    {k : ℕ} (hk : Nat.Coprime k (orderOf g₀)) : IsConj g₀ (g₀ ^ k) := by
  have hp_dvd : p ∣ orderOf g₀ := by
    have h1 : g₀ ^ orderOf g₀ = 1 := pow_orderOf_eq_one g₀
    rw [pow_mem_P g₀ hb0 hc0 (orderOf g₀)] at h1
    have ha' := congrArg AffineWreath.a h1
    simp only [one_a] at ha'
    exact (ZMod.natCast_eq_zero_iff (orderOf g₀) p).mp ((mul_eq_zero.mp ha').resolve_right ha0)
  have hk_p : Nat.Coprime k p := hk.coprime_dvd_right hp_dvd
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro h0
    have hgcd : p ∣ Nat.gcd k p := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff k p).mp h0) dvd_rfl
    rw [hk_p.gcd_eq_one] at hgcd
    exact absurd (Nat.le_of_dvd one_pos hgcd) (not_le_of_gt hp.out.one_lt)
  obtain ⟨d, hd⟩ := hprim (Units.mk0 (k : ZMod p) hk_ne)
  have hka : (k : ZMod p) * g₀.a ≠ 0 := mul_ne_zero hk_ne ha0
  let v_k : ZMod p → ZMod p := fun i => ∑ j ∈ Finset.range k, g₀.v (i - (j : ZMod p) * g₀.a)
  have hsum_vk : ∑ i, v_k i = (k : ZMod p) * ∑ i, g₀.v i := by
    simp only [v_k]
    rw [Finset.sum_comm]
    have hshift : ∀ j : ℕ, ∑ i : ZMod p, g₀.v (i - (j : ZMod p) * g₀.a) = ∑ i, g₀.v i := by
      intro j
      exact Fintype.sum_equiv (Equiv.subRight ((j : ZMod p) * g₀.a))
        (fun i => g₀.v (i - (j : ZMod p) * g₀.a)) g₀.v (fun _ => rfl)
    simp [hshift]
  have hsum_diff : ∑ i, (v_k - act r 0 d d g₀.v) i = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum_vk, sum_act_t1t2, hd]
    simp
  obtain ⟨w, hw⟩ := exists_preimage_shift (r := r) hka hsum_diff
  have h1 : IsConj g₀ ⟨act r 0 d d g₀.v, (k : ZMod p) * g₀.a, 0, 0⟩ := by
    refine isConj_iff.mpr ⟨⟨0, 0, d, d⟩, ?_⟩
    have hg_eq : g₀ = ⟨g₀.v, g₀.a, 0, 0⟩ := by ext <;> simp [hb0, hc0]
    rw [hg_eq, conj_t1t2_case2]
    ext <;> simp [hd]
  have h2 : IsConj ⟨act r 0 d d g₀.v, (k : ZMod p) * g₀.a, 0, 0⟩ (g₀ ^ k) := by
    refine isConj_iff.mpr ⟨⟨w, 0, 0, 0⟩, ?_⟩
    rw [conj_V, pow_mem_P g₀ hb0 hc0 k, hw]
    ext i
    · simp [v_k]
    · rfl
    · rfl
    · rfl
  exact h1.trans h2

private lemma isRat_case3 (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    (hp_rat : (p - 1) ∣ 2) {g₀ : AffineWreath p r}
    (ha0 : g₀.a ≠ 0) (hb0 : g₀.b = 0) (hc0 : g₀.c ≠ 0)
    {k : ℕ} (hk : Nat.Coprime k (orderOf g₀)) : IsConj g₀ (g₀ ^ k) := by
  have hrc_ne : ((rpow r g₀.c : (ZMod p)ˣ) : ZMod p) ≠ 1 := by
    intro h1
    exact hc0 ((rpow_injective hprim) (by rw [rpow_zero]; exact Units.ext h1))
  have hconj := case3_conj_to_zero (r := r) g₀.v g₀.a g₀.c hrc_ne
  have hg₀_eq : g₀ = ⟨g₀.v, g₀.a, 0, g₀.c⟩ := by ext <;> simp [hb0]
  rw [hg₀_eq] at hk ⊢
  rw [hconj.orderOf_eq] at hk
  set g₁ : AffineWreath p r := ⟨0, g₀.a, 0, g₀.c⟩
  have hp_dvd : p ∣ orderOf g₁ := by
    have h1 : g₁ ^ orderOf g₁ = 1 := pow_orderOf_eq_one g₁
    change (⟨0, g₀.a, 0, g₀.c⟩ : AffineWreath p r) ^ orderOf g₁ = 1 at h1
    rw [pow_case3 g₀.a g₀.c (orderOf g₁)] at h1
    have ha' := congrArg AffineWreath.a h1
    simp only [one_a] at ha'
    exact (ZMod.natCast_eq_zero_iff (orderOf g₁) p).mp ((mul_eq_zero.mp ha').resolve_right ha0)
  have hq_dvd_pm1 : addOrderOf g₀.c ∣ p - 1 := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hq_dvd_ord : addOrderOf g₀.c ∣ orderOf g₁ := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    have h1 : g₁ ^ orderOf g₁ = 1 := pow_orderOf_eq_one g₁
    change (⟨0, g₀.a, 0, g₀.c⟩ : AffineWreath p r) ^ orderOf g₁ = 1 at h1
    rw [pow_case3 g₀.a g₀.c (orderOf g₁)] at h1
    exact congrArg AffineWreath.c h1
  have hk_p : Nat.Coprime k p := hk.coprime_dvd_right hp_dvd
  have hk_q : Nat.Coprime k (addOrderOf g₀.c) := hk.coprime_dvd_right hq_dvd_ord
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro h0
    have hgcd : p ∣ Nat.gcd k p := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff k p).mp h0) dvd_rfl
    rw [hk_p.gcd_eq_one] at hgcd
    exact absurd (Nat.le_of_dvd one_pos hgcd) (not_le_of_gt hp.out.one_lt)
  have hpos : k • g₀.c = g₀.c :=
    nsmul_eq_self_of_dvd (coprime_dvd_two (hq_dvd_pm1.trans hp_rat) hk_q)
  obtain ⟨d, hd⟩ := hprim (Units.mk0 (k : ZMod p) hk_ne)
  have h1 : IsConj g₁ (g₁ ^ k) := by
    refine isConj_iff.mpr ⟨⟨0, 0, d, 0⟩, ?_⟩
    change (⟨0, 0, d, 0⟩ : AffineWreath p r) * g₁ *
        (⟨0, 0, d, 0⟩ : AffineWreath p r)⁻¹ = g₁ ^ k
    rw [conj_t1_case3, pow_case3]
    ext
    · rfl
    · simp [g₁, hd]
    · rfl
    · simp [g₁, hpos]
  exact hconj.trans (h1.trans (hconj.symm.pow k))

private lemma isRat_case4 (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    (hp_rat : (p - 1) ∣ 2) {g₀ : AffineWreath p r} (ha0 : g₀.a = 0)
    {k : ℕ} (hk : Nat.Coprime k (orderOf g₀)) : IsConj g₀ (g₀ ^ k) := by
  obtain ⟨v₀, hfix, hconj⟩ := case4_conj_to_fixed (r := r) g₀.v g₀.b g₀.c
  have hg₀_eq : g₀ = ⟨g₀.v, 0, g₀.b, g₀.c⟩ := by ext <;> simp [ha0]
  rw [hg₀_eq] at hk ⊢
  rw [hconj.orderOf_eq] at hk
  set g₁ : AffineWreath p r := ⟨v₀, 0, g₀.b, g₀.c⟩
  set bc : ZMod (p - 1) × ZMod (p - 1) := (g₀.b, g₀.c)
  have hq_dvd_pm1 : addOrderOf bc ∣ p - 1 := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    ext <;> simp [bc, nsmul_eq_mul]
  have hq_dvd_ord : addOrderOf bc ∣ orderOf g₁ := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    have h1 : g₁ ^ orderOf g₁ = 1 := pow_orderOf_eq_one g₁
    change (⟨v₀, 0, g₀.b, g₀.c⟩ : AffineWreath p r) ^ orderOf g₁ = 1 at h1
    rw [pow_case4 v₀ g₀.b g₀.c hfix (orderOf g₁)] at h1
    exact Prod.ext (congrArg AffineWreath.b h1) (congrArg AffineWreath.c h1)
  have hkq : Nat.Coprime k (addOrderOf bc) := hk.coprime_dvd_right hq_dvd_ord
  have hpos : k • bc = bc :=
    nsmul_eq_self_of_dvd (coprime_dvd_two (hq_dvd_pm1.trans hp_rat) hkq)
  have h1 : IsConj g₁ (g₁ ^ k) := by
    by_cases hv₀ : v₀ = 0
    · have hpow : g₁ ^ k = g₁ := by
        change (⟨v₀, 0, g₀.b, g₀.c⟩ : AffineWreath p r) ^ k = ⟨v₀, 0, g₀.b, g₀.c⟩
        rw [pow_case4 v₀ g₀.b g₀.c hfix k]
        ext
        · simp [hv₀]
        · simp
        · exact congrArg Prod.fst hpos
        · exact congrArg Prod.snd hpos
      rw [hpow]
    · have hp_dvd : p ∣ orderOf g₁ := by
        have hpow1 : g₁ ^ orderOf g₁ = 1 := pow_orderOf_eq_one g₁
        change (⟨v₀, 0, g₀.b, g₀.c⟩ : AffineWreath p r) ^ orderOf g₁ = 1 at hpow1
        rw [pow_case4 v₀ g₀.b g₀.c hfix (orderOf g₁)] at hpow1
        have hv : ∃ i, v₀ i ≠ 0 := by
          by_contra h; push_neg at h; exact hv₀ (funext h)
        obtain ⟨i, hi⟩ := hv
        have hvi := congrArg (fun x : AffineWreath p r => x.v i) hpow1
        simp only [one_v, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hvi
        exact (ZMod.natCast_eq_zero_iff (orderOf g₁) p).mp ((mul_eq_zero.mp hvi).resolve_right hi)
      have hk_p : Nat.Coprime k p := hk.coprime_dvd_right hp_dvd
      have hk_ne : (k : ZMod p) ≠ 0 := by
        intro h0
        have hgcd : p ∣ Nat.gcd k p := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff k p).mp h0) dvd_rfl
        rw [hk_p.gcd_eq_one] at hgcd
        exact absurd (Nat.le_of_dvd one_pos hgcd) (not_le_of_gt hp.out.one_lt)
      obtain ⟨d, hd⟩ := hprim (Units.mk0 (k : ZMod p) hk_ne)
      refine isConj_iff.mpr ⟨⟨0, 0, 0, d⟩, ?_⟩
      change (⟨0, 0, 0, d⟩ : AffineWreath p r) * g₁ *
          (⟨0, 0, 0, d⟩ : AffineWreath p r)⁻¹ = g₁ ^ k
      rw [conj_t2, pow_case4 v₀ g₀.b g₀.c hfix k]
      ext
      · simp [g₁, hd]
      · rfl
      · exact (congrArg Prod.fst hpos).symm
      · exact (congrArg Prod.snd hpos).symm
  exact hconj.trans (h1.trans (hconj.symm.pow k))

private lemma isRat_of_b_zero (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    (hp_rat : (p - 1) ∣ 2) (g : AffineWreath p r) (hb : g.b = 0)
    {k : ℕ} (hk : Nat.Coprime k (orderOf g)) : IsConj g (g ^ k) := by
  by_cases ha : g.a = 0
  · by_cases hc : g.c = 0
    · exact isRat_case1 hprim ha hb hc hk
    · exact isRat_case4 hprim hp_rat ha hk
  · by_cases hc : g.c = 0
    · exact isRat_case2 hprim ha hb hc hk
    · exact isRat_case3 hprim hp_rat ha hb hc hk

theorem isRationalGroup_of_primitiveRoot
    (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    (hp_rat : (p - 1) ∣ 2) : IsRationalGroup (AffineWreath p r) := by
  intro g y hgy
  obtain ⟨k, hk, rfl⟩ := exists_coprime_pow_of_zpowers_eq hgy
  by_cases hb : g.b = 0
  · exact isRat_of_b_zero hprim hp_rat g hb hk
  · have hb' : ((rpow r g.b : (ZMod p)ˣ) : ZMod p) ≠ 1 := by
      intro h1
      exact hb ((rpow_injective hprim) (by rw [rpow_zero]; exact Units.ext h1))
    obtain ⟨v', hconj⟩ := conj_s_elim_a g hb'
    let g₀ : AffineWreath p r := ⟨v', 0, g.b, g.c⟩
    have ha0 : g₀.a = 0 := rfl
    have hk₀ : Nat.Coprime k (orderOf g₀) := by
      have hord : orderOf g = orderOf g₀ := hconj.orderOf_eq
      simpa [hord] using hk
    have h1 : IsConj g₀ (g₀ ^ k) := isRat_case4 hprim hp_rat ha0 hk₀
    exact hconj.trans (h1.trans (hconj.symm.pow k))

/-- Complete Theorem 1(1): `G_p` is a cut group iff `p ∈ {2, 3, 5, 7}`. -/
theorem isCutGroup_iff
    (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u) :
    IsCutGroup (AffineWreath p r) ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  constructor
  · exact prime_mem_of_isCutGroup
  · intro h
    apply isCutGroup_of_primitiveRoot hprim
    rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Complete Theorem 1(2): `G_p` is a rational group iff `p ∈ {2, 3}`. -/
theorem isRationalGroup_iff
    (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u) :
    IsRationalGroup (AffineWreath p r) ↔ p = 2 ∨ p = 3 := by
  constructor
  · exact prime_two_or_three_of_isRationalGroup
  · intro h
    apply isRationalGroup_of_primitiveRoot hprim
    rcases h with rfl | rfl <;> decide

end AffineWreath

#print axioms AffineWreath.isCutGroup_iff
#print axioms AffineWreath.isRationalGroup_iff

end Kourovka204c
