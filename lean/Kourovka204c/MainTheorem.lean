import Kourovka204c.SylowExponent

namespace IsConj

/-- Conjugacy is preserved by inversion. -/
lemma inv {G : Type*} [Group G] {a b : G} (h : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  rw [isConj_iff] at h ⊢
  obtain ⟨c, rfl⟩ := h
  use c
  group

/-- Conjugate elements have the same order. -/
lemma orderOf_eq {G : Type*} [Group G] {a b : G} (h : IsConj a b) : orderOf a = orderOf b := by
  rw [isConj_iff] at h
  obtain ⟨c, rfl⟩ := h
  exact (MulEquiv.orderOf_eq (MulAut.conj c) a).symm

end IsConj

namespace Kourovka204c

/-- Arithmetic core for cut groups: every unit modulo a divisor of 4 or 6 is ±1. -/
lemma coprime_dvd_four_or_six {q k : ℕ} (hq : q ∣ 4 ∨ q ∣ 6) (hk : Nat.Coprime k q) :
    (q : ℤ) ∣ ((k : ℤ) - 1) ∨ (q : ℤ) ∣ ((k : ℤ) + 1) := by
  have hcases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6 := by
    rcases hq with h4 | h6
    · have hle : q ≤ 4 := Nat.le_of_dvd (by decide) h4
      have hpos : 0 < q := Nat.pos_of_dvd_of_pos h4 (by decide)
      interval_cases q <;> simp_all
    · have hle : q ≤ 6 := Nat.le_of_dvd (by decide) h6
      have hpos : 0 < q := Nat.pos_of_dvd_of_pos h6 (by decide)
      interval_cases q <;> simp_all
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · left; exact one_dvd _
  · left
    have hmod : k % 2 = 1 := by
      have hne : k % 2 ≠ 0 := by
        intro h0
        have h2 : 2 ∣ Nat.gcd k 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
        rw [hk.gcd_eq_one] at h2
        omega
      omega
    omega
  · have hne : k % 3 ≠ 0 := by
      intro h0
      have h3 : 3 ∣ Nat.gcd k 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
      rw [hk.gcd_eq_one] at h3
      omega
    have : k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with h1 | h2
    · left; omega
    · right; omega
  · have hne : k % 2 ≠ 0 := by
      intro h0
      have h2 : 2 ∣ Nat.gcd k 4 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by decide)
      rw [hk.gcd_eq_one] at h2
      omega
    have : k % 4 = 1 ∨ k % 4 = 3 := by omega
    rcases this with h1 | h3
    · left; omega
    · right; omega
  · have hne2 : k % 2 ≠ 0 := by
      intro h0
      have h2 : 2 ∣ Nat.gcd k 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by decide)
      rw [hk.gcd_eq_one] at h2
      omega
    have hne3 : k % 3 ≠ 0 := by
      intro h0
      have h3 : 3 ∣ Nat.gcd k 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by decide)
      rw [hk.gcd_eq_one] at h3
      omega
    have : k % 6 = 1 ∨ k % 6 = 5 := by omega
    rcases this with h1 | h5
    · left; omega
    · right; omega

/-- Arithmetic core for rational groups: every unit modulo a divisor of 2 is +1. -/
lemma coprime_dvd_two {q k : ℕ} (hq : q ∣ 2) (hk : Nat.Coprime k q) :
    (q : ℤ) ∣ ((k : ℤ) - 1) := by
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hq
  have hpos : 0 < q := Nat.pos_of_dvd_of_pos hq (by decide)
  interval_cases q
  · exact one_dvd _
  · have hne : k % 2 ≠ 0 := by
      intro h0
      have h2 : 2 ∣ Nat.gcd k 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
      rw [hk.gcd_eq_one] at h2
      omega
    omega

/-- In a finite group, equal cyclic subgroups imply `y = x^k` with `gcd(k, orderOf x) = 1`. -/
lemma exists_coprime_pow_of_zpowers_eq {G : Type*} [Group G] [Fintype G] {x y : G}
    (hxy : Subgroup.zpowers x = Subgroup.zpowers y) :
    ∃ k : ℕ, Nat.Coprime k (orderOf x) ∧ y = x ^ k := by
  have hy : y ∈ Subgroup.zpowers x := hxy ▸ Subgroup.mem_zpowers y
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hy
  set o := orderOf x
  have ho : 0 < o := orderOf_pos x
  have hoz : (0 : ℤ) < (o : ℤ) := Int.natCast_pos.mpr ho
  set k : ℕ := (m % (o : ℤ)).toNat
  have hk_cast : (k : ℤ) = m % (o : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hoz.ne')
  have hxk : x ^ k = y := by
    rw [← zpow_natCast, hk_cast, zpow_mod_orderOf, hm]
  have hord : orderOf y = o := by
    have hc : Nat.card (Subgroup.zpowers x) = Nat.card (Subgroup.zpowers y) := by rw [hxy]
    rw [Nat.card_zpowers, Nat.card_zpowers] at hc
    exact hc.symm
  have hgcd : Nat.gcd o k = 1 := by
    by_cases ho1 : o = 1
    · simp [ho1]
    · have hk_ne : k ≠ 0 := by
        intro hk0
        rw [hk0, pow_zero] at hxk
        rw [← hxk, orderOf_one] at hord
        exact ho1 hord.symm
      have hp' : orderOf (x ^ k) = o / Nat.gcd o k := orderOf_pow' x hk_ne
      rw [hxk, hord] at hp'
      have hdvd : Nat.gcd o k ∣ o := Nat.gcd_dvd_left o k
      have hmul : (o / Nat.gcd o k) * Nat.gcd o k = o := Nat.div_mul_cancel hdvd
      have hmul' : o * Nat.gcd o k = o := by
        rw [← hp'] at hmul
        exact hmul
      exact Nat.mul_left_cancel ho (by simpa using hmul')
  exact ⟨k, by rw [Nat.coprime_comm]; exact hgcd, hxk.symm⟩

namespace AffineWreath

variable {p : ℕ} [hp : Fact p.Prime] {r : (ZMod p)ˣ}

/-! ### Basic Conjugation Identities -/

lemma conj_V (w : ZMod p → ZMod p) (g : AffineWreath p r) :
    (⟨w, 0, 0, 0⟩ : AffineWreath p r) * g * (⟨w, 0, 0, 0⟩ : AffineWreath p r)⁻¹ =
      ⟨g.v + (w - act r g.a g.b g.c w), g.a, g.b, g.c⟩ := by
  ext i
  · simp only [mul_v, mul_a, mul_b, mul_c, inv_v, inv_a, inv_b, inv_c, act_one, rpow_zero,
      Units.val_one, one_mul, zero_add, add_zero, neg_zero, act_neg_vec, Pi.neg_apply, Pi.add_apply,
      Pi.sub_apply]
    ring
  · simp
  · simp
  · simp

lemma conj_t2 (d : ZMod (p - 1)) (g : AffineWreath p r) :
    (⟨0, 0, 0, d⟩ : AffineWreath p r) * g * (⟨0, 0, 0, d⟩ : AffineWreath p r)⁻¹ =
      ⟨((rpow r d : (ZMod p)ˣ) : ZMod p) • g.v, g.a, g.b, g.c⟩ := by
  ext i
  · simp only [mul_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add, act_zero_vec,
      act, rpow_zero, Units.val_one, neg_zero, one_mul, sub_zero, add_zero]
    change ((rpow r d : (ZMod p)ˣ) : ZMod p) * g.v i + _ = _
    have hz : ((⟨0, 0, 0, d⟩ : AffineWreath p r)⁻¹).v = 0 := by
      change -(act r _ _ _ 0) = 0; simp [act_zero_vec]
    simp [hz, act_zero_vec]
  · simp
  · simp
  · simp

lemma conj_t1_case3 (d : ZMod (p - 1)) (a : ZMod p) (c : ZMod (p - 1)) :
    (⟨0, 0, d, 0⟩ : AffineWreath p r) * ⟨0, a, 0, c⟩ * (⟨0, 0, d, 0⟩ : AffineWreath p r)⁻¹ =
      ⟨0, ((rpow r d : (ZMod p)ˣ) : ZMod p) * a, 0, c⟩ := by
  ext i
  · have hz : ((⟨0, 0, d, 0⟩ : AffineWreath p r)⁻¹).v = 0 := by
      change -(act r _ _ _ 0) = 0; simp [act_zero_vec]
    simp [hz, act_zero_vec]
  · simp
  · simp
  · simp

lemma conj_t1t2_case2 (d : ZMod (p - 1)) (v : ZMod p → ZMod p) (a : ZMod p) :
    (⟨0, 0, d, d⟩ : AffineWreath p r) * ⟨v, a, 0, 0⟩ * (⟨0, 0, d, d⟩ : AffineWreath p r)⁻¹ =
      ⟨act r 0 d d v, ((rpow r d : (ZMod p)ˣ) : ZMod p) * a, 0, 0⟩ := by
  ext i
  · have hz : ((⟨0, 0, d, d⟩ : AffineWreath p r)⁻¹).v = 0 := by
      change -(act r _ _ _ 0) = 0; simp [act_zero_vec]
    simp [hz, act_zero_vec]
  · simp
  · simp
  · simp

lemma conj_s_elim_a (g : AffineWreath p r) (hb : ((rpow r g.b : (ZMod p)ˣ) : ZMod p) ≠ 1) :
    ∃ v' : ZMod p → ZMod p,
      IsConj g (⟨v', 0, g.b, g.c⟩ : AffineWreath p r) := by
  let u : ZMod p := g.a * (1 - ((rpow r g.b : (ZMod p)ˣ) : ZMod p))⁻¹
  let x : AffineWreath p r := ⟨0, -u, 0, 0⟩
  refine ⟨(x * g * x⁻¹).v, ?_⟩
  rw [isConj_iff]
  refine ⟨x, ?_⟩
  have h1 : 1 - ((rpow r g.b : (ZMod p)ˣ) : ZMod p) ≠ 0 := sub_ne_zero.mpr hb.symm
  ext i
  · rfl
  · simp only [mul_a, mul_b, inv_a, x, rpow_zero, Units.val_one, one_mul, neg_zero, add_zero,
      zero_add, neg_neg]
    have : -u + g.a + ((rpow r g.b : (ZMod p)ˣ) : ZMod p) * u =
        g.a - (1 - ((rpow r g.b : (ZMod p)ˣ) : ZMod p)) * u := by ring
    rw [this]
    simp only [u]
    rw [← mul_assoc, mul_comm (1 - ((rpow r g.b : (ZMod p)ˣ) : ZMod p)) g.a, mul_assoc,
      mul_inv_cancel₀ h1, mul_one, sub_self]
  · simp [x]
  · simp [x]

/-! ### Explicit Linear Algebra Lemmas for Cases 2, 3, 4 -/

/-- Case 2 explicit preimage: if `∑ u = 0` and `a ≠ 0`, then `u = (I - s^a) w` explicitly. -/
lemma exists_preimage_shift {a : ZMod p} (ha : a ≠ 0) {u : ZMod p → ZMod p}
    (hu : ∑ i : ZMod p, u i = 0) :
    ∃ w : ZMod p → ZMod p, w - act r a 0 0 w = u := by
  let w : ZMod p → ZMod p := fun x => ∑ t ∈ Finset.range (a⁻¹ * x).val, u (((t + 1 : ℕ) : ZMod p) * a)
  refine ⟨w, ?_⟩
  ext x
  simp only [Pi.sub_apply, act, rpow_zero, Units.val_one, one_mul, neg_zero]
  set y : ZMod p := a⁻¹ * x
  have hya : y * a = x := by
    simp only [y]
    rw [mul_assoc, mul_comm x a, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have hy_sub : a⁻¹ * (x - a) = y - 1 := by
    simp [y, mul_sub, inv_mul_cancel₀ ha]
  change w x - w (x - a) = u x
  by_cases hy0 : y = 0
  · have hx0 : x = 0 := by rw [← hya, hy0, zero_mul]
    have hval1 : (a⁻¹ * x).val = 0 := by simp [y, hy0]
    have hval2 : (a⁻¹ * (x - a)).val = p - 1 := by
      rw [hy_sub, hy0, zero_sub]
      have hneg1 : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hneg1, ZMod.val_natCast_of_lt (Nat.sub_lt hp.out.pos one_pos)]
    have hsum_all : ∑ t ∈ Finset.range p, u ((t : ZMod p) * a) = 0 := by
      rw [sum_range_prime_zmod (f := fun t => u (t * a))]
      have := Fintype.sum_equiv (Equiv.mulRight₀ a ha) (fun t => u (t * a)) u (fun _ => rfl)
      rw [this, hu]
    have hsplit : ∑ t ∈ Finset.range p, u ((t : ZMod p) * a) =
        (∑ t ∈ Finset.range (p - 1), u (((t + 1 : ℕ) : ZMod p) * a)) + u 0 := by
      have h := Finset.sum_range_succ' (fun t : ℕ => u ((t : ZMod p) * a)) (p - 1)
      simpa [Nat.sub_add_cancel hp.out.one_lt.le] using h
    rw [hsplit] at hsum_all
    have hS : -(∑ t ∈ Finset.range (p - 1), u (((t + 1 : ℕ) : ZMod p) * a)) = u 0 :=
      (neg_eq_iff_add_eq_zero).mpr hsum_all
    simp only [w, hval1, hval2]
    simp only [hx0, Finset.range_zero, Finset.sum_empty, zero_sub]
    simpa using hS
  · have hpos : 0 < y.val := Nat.pos_of_ne_zero (fun h0 => hy0 ((ZMod.val_eq_zero y).mp h0))
    set m := y.val - 1
    have hm_succ : y.val = m + 1 := (Nat.sub_add_cancel hpos).symm
    have hm_lt : m < p := lt_of_le_of_lt (Nat.sub_le _ _) y.val_lt
    have hval2 : (a⁻¹ * (x - a)).val = m := by
      rw [hy_sub]
      have hcast : (m : ZMod p) = y - 1 := by
        have hyc : (y.val : ZMod p) = y := ZMod.natCast_zmod_val y
        rw [hm_succ, Nat.cast_add, Nat.cast_one] at hyc
        exact eq_sub_of_add_eq hyc
      rw [← hcast, ZMod.val_natCast_of_lt hm_lt]
    simp only [w, hval2]
    change (∑ t ∈ Finset.range y.val, u (((t + 1 : ℕ) : ZMod p) * a)) -
      (∑ t ∈ Finset.range m, u (((t + 1 : ℕ) : ZMod p) * a)) = u x
    rw [hm_succ, Finset.sum_range_succ, add_sub_cancel_left]
    rw [← hm_succ, ZMod.natCast_zmod_val, hya]

lemma sum_act_t1t2 (d : ZMod (p - 1)) (v : ZMod p → ZMod p) :
    ∑ i : ZMod p, act r 0 d d v i = ((rpow r d : (ZMod p)ˣ) : ZMod p) * ∑ i : ZMod p, v i := by
  simp only [act, sub_zero, ← Finset.mul_sum]
  congr 1
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ _ (Units.ne_zero (rpow r (-d)))
  exact Fintype.sum_equiv e (fun i => v (((rpow r (-d) : (ZMod p)ˣ) : ZMod p) * i)) v (fun _ => rfl)

/-- Case 3 explicit inversion of `I - r^c s^a`. -/
lemma case3_conj_to_zero (v : ZMod p → ZMod p) (a : ZMod p) (c : ZMod (p - 1))
    (hc : ((rpow r c : (ZMod p)ˣ) : ZMod p) ≠ 1) :
    IsConj (⟨v, a, 0, c⟩ : AffineWreath p r) ⟨0, a, 0, c⟩ := by
  set α : ZMod p := ((rpow r c : (ZMod p)ˣ) : ZMod p)
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hc.symm
  let w : ZMod p → ZMod p :=
    -(1 - α)⁻¹ • ∑ j ∈ Finset.range p, act r ((j : ZMod p) * a) 0 (j • c) v
  rw [isConj_iff]
  refine ⟨⟨w, 0, 0, 0⟩, ?_⟩
  rw [conj_V]
  ext i
  · simp only [Pi.add_apply, Pi.sub_apply, zero_add]
    have hact_w : act r a 0 c w =
        -(1 - α)⁻¹ • ∑ j ∈ Finset.range p, act r (((j + 1 : ℕ) : ZMod p) * a) 0 ((j + 1) • c) v := by
      simp only [w, act_smul_vec]
      congr 1
      ext x
      simp only [act, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [rpow_zero, Units.val_one, one_mul, neg_zero, succ_nsmul, rpow_add, Units.val_mul,
        Nat.cast_succ]
      ring_nf
    have htel : (∑ j ∈ Finset.range p, act r ((j : ZMod p) * a) 0 (j • c) v) -
        (∑ j ∈ Finset.range p, act r (((j + 1 : ℕ) : ZMod p) * a) 0 ((j + 1) • c) v) =
        (1 - α) • v := by
      ext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [← Finset.sum_sub_distrib]
      have hsub := Finset.sum_range_sub' (fun j => act r ((j : ZMod p) * a) 0 (j • c) v x) p
      have h0 : act r ((0 : ℕ) * a) 0 (0 • c) v x = v x := by simp [act]
      have hp_term : act r ((p : ℕ) * a) 0 (p • c) v x = α * v x := by
        have hpc : p • c = c := by
          rw [nsmul_eq_mul, natCast_prime_zmod_sub_one, one_mul]
        simp [act, hpc, α]
      rw [hsub, h0, hp_term]
      ring
    have hdiff : w - act r a 0 c w = -v := by
      rw [hact_w, ← smul_sub, htel, smul_smul, neg_mul, inv_mul_cancel₀ h1α, neg_one_smul]
    have := congrFun hdiff i
    simp only [Pi.sub_apply, Pi.neg_apply] at this
    rw [this, add_neg_cancel]
    simp
  · rfl
  · rfl
  · rfl

/-- Case 4 explicit projection onto `ker(I - h)` using `(p - 1 : ZMod p) = -1`. -/
lemma case4_conj_to_fixed (v : ZMod p → ZMod p) (b c : ZMod (p - 1)) :
    ∃ v₀ : ZMod p → ZMod p,
      act r 0 b c v₀ = v₀ ∧ IsConj (⟨v, 0, b, c⟩ : AffineWreath p r) ⟨v₀, 0, b, c⟩ := by
  let f : ℕ → (ZMod p → ZMod p) := fun j => act r 0 (j • b) (j • c) v
  have hf_step : ∀ j, act r 0 b c (f j) = f (j + 1) := fun j => by
    simp only [f, act_comp, mul_zero, add_zero, succ_nsmul, add_comm]
  have hf_zero : f 0 = v := by simp [f, act_one]
  have hf_per : f (p - 1) = v := by
    have hb : (p - 1) • b = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hc : (p - 1) • c = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    simp [f, hb, hc, act_one]
  let v₀ : ZMod p → ZMod p := -(∑ j ∈ Finset.range (p - 1), f j)
  let w : ZMod p → ZMod p := ∑ j ∈ Finset.range (p - 1), ∑ l ∈ Finset.range j, f l
  refine ⟨v₀, ?_, ?_⟩
  · -- act r 0 b c v₀ = v₀
    have hshift : act r 0 b c (∑ j ∈ Finset.range (p - 1), f j) =
        ∑ j ∈ Finset.range (p - 1), f (j + 1) := by
      ext x
      simp only [act, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have := congrFun (hf_step j) x
      simpa [act] using this
    have heq : ∑ j ∈ Finset.range (p - 1), f (j + 1) = ∑ j ∈ Finset.range (p - 1), f j := by
      ext x
      have hsub := Finset.sum_range_sub (fun j => f j x) (p - 1)
      have hperx : f (p - 1) x = f 0 x := by rw [hf_per, hf_zero]
      rw [hperx, sub_self] at hsub
      exact eq_of_sub_eq_zero (by simpa [Finset.sum_sub_distrib] using hsub)
    simp only [v₀, act_neg_vec, hshift, heq]
  · -- IsConj via w
    rw [isConj_iff]
    refine ⟨⟨w, 0, 0, 0⟩, ?_⟩
    rw [conj_V]
    ext x
    · have hact_w : act r 0 b c w x =
          ∑ j ∈ Finset.range (p - 1), ∑ l ∈ Finset.range j, f (l + 1) x := by
        simp only [w, act, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
        have := congrFun (hf_step l) x
        simpa [act] using this
      have hdiff : w x - act r 0 b c w x =
          ∑ j ∈ Finset.range (p - 1), (v x - f j x) := by
        rw [hact_w]
        simp only [w, Finset.sum_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← hf_zero]
        exact Finset.sum_range_sub' (fun l => f l x) j
      have hm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self, zero_sub, Nat.cast_one]
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [hdiff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hm1]
      simp only [v₀, Pi.neg_apply, Finset.sum_apply]
      ring
    · rfl
    · rfl
    · rfl

/-! ### Power Formulas for Cases 3 and 4 -/

lemma pow_case3 (a : ZMod p) (c : ZMod (p - 1)) (k : ℕ) :
    (⟨0, a, 0, c⟩ : AffineWreath p r) ^ k = ⟨0, (k : ZMod p) * a, 0, k • c⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext
    · simp [act_zero_vec]
    · simp [Nat.cast_succ]; ring
    · simp
    · simp [succ_nsmul]; ring

lemma pow_case4 (v₀ : ZMod p → ZMod p) (b c : ZMod (p - 1))
    (hfix : act r 0 b c v₀ = v₀) (k : ℕ) :
    (⟨v₀, 0, b, c⟩ : AffineWreath p r) ^ k = ⟨(k : ZMod p) • v₀, 0, k • b, k • c⟩ := by
  have hfix_k : ∀ n : ℕ, act r 0 (n • b) (n • c) v₀ = v₀ := by
    intro n
    induction n with
    | zero => simp [act_one]
    | succ n ihn =>
      rw [succ_nsmul, succ_nsmul]
      simp only [nsmul_eq_mul]
      have hcomp := act_comp (r := r) 0 0 (n • b) b (n • c) c v₀
      simp at hcomp
      rw [hfix] at hcomp
      rw [← hcomp]
      simpa only [nsmul_eq_mul] using ihn
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i
    · simp only [mul_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfix_k k, Nat.cast_succ]
      ring
    · simp
    · simp [succ_nsmul]; ring
    · simp [succ_nsmul]; ring

/-- Auxiliary lemma: if `(q : ℤ) ∣ k - 1` or `(q : ℤ) ∣ k + 1` with `q = addOrderOf x`,
then `k • x = x` or `k • x = -x`. -/
lemma nsmul_eq_self_or_neg {M : Type*} [AddCommGroup M] {x : M} {k : ℕ}
    (h : (addOrderOf x : ℤ) ∣ ((k : ℤ) - 1) ∨ (addOrderOf x : ℤ) ∣ ((k : ℤ) + 1)) :
    k • x = x ∨ k • x = -x := by
  rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
  · left
    have hk : (k : ℤ) = (addOrderOf x : ℤ) * m + 1 := by omega
    rw [← natCast_zsmul, hk, add_zsmul, one_zsmul, mul_comm (addOrderOf x : ℤ) m, mul_zsmul,
      natCast_zsmul, addOrderOf_nsmul_eq_zero, zsmul_zero, zero_add]
  · right
    have hk : (k : ℤ) = (addOrderOf x : ℤ) * m - 1 := by omega
    rw [← natCast_zsmul, hk, sub_zsmul, one_zsmul, mul_comm (addOrderOf x : ℤ) m, mul_zsmul,
      natCast_zsmul, addOrderOf_nsmul_eq_zero, zsmul_zero, zero_add]

lemma rpow_injective (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u) :
    Function.Injective (rpow r) := by
  have hsurj : Function.Surjective (rpow r) := hprim
  have hcard : Fintype.card (ZMod (p - 1)) = Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card, ZMod.card_units]
  exact (Fintype.bijective_iff_surjective_and_card (rpow r)).mpr ⟨hsurj, hcard⟩ |>.1

lemma isCut_case1 (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    (g : AffineWreath p r) (ha : g.a = 0) (hb : g.b = 0) (hc : g.c = 0) :
    ∀ k : ℕ, Nat.Coprime k (orderOf g) →
      IsConj g (g ^ k) ∨ IsConj g (g ^ k)⁻¹ := by
  intro k hk
  by_cases hv : g.v = 0
  · left
    have hg1 : g = 1 := by ext <;> simp [hv, ha, hb, hc]
    rw [hg1, one_pow]
  · left
    have hp_dvd : p ∣ orderOf g := by
      have hpow1 : g ^ orderOf g = 1 := pow_orderOf_eq_one g
      rw [pow_mem_P g hb hc (orderOf g)] at hpow1
      have hv' : ∃ i, g.v i ≠ 0 := by
        by_contra h; push_neg at h; exact hv (funext h)
      obtain ⟨i, hi⟩ := hv'
      have hvi := congrArg (fun x : AffineWreath p r => x.v i) hpow1
      simp only [one_v, Pi.zero_apply, ha, mul_zero, sub_zero, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at hvi
      exact (ZMod.natCast_eq_zero_iff (orderOf g) p).mp ((mul_eq_zero.mp hvi).resolve_right hi)
    have hk_p : Nat.Coprime k p := hk.coprime_dvd_right hp_dvd
    have hk_ne : (k : ZMod p) ≠ 0 := by
      intro h0
      have hgcd : p ∣ Nat.gcd k p := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff k p).mp h0) dvd_rfl
      rw [hk_p.gcd_eq_one] at hgcd
      exact absurd (Nat.le_of_dvd one_pos hgcd) (not_le_of_gt hp.out.one_lt)
    obtain ⟨d, hd⟩ := hprim (Units.mk0 (k : ZMod p) hk_ne)
    refine isConj_iff.mpr ⟨⟨0, 0, 0, d⟩, ?_⟩
    rw [conj_t2, pow_mem_P g hb hc k]
    ext i
    · simp [hd, ha]
    · simp [ha]
    · simp [hb]
    · simp [hc]

lemma isCut_case4 (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    (hp_cut : (p - 1) ∣ 4 ∨ (p - 1) ∣ 6)
    (g : AffineWreath p r) (ha : g.a = 0) (hbc : ¬ (g.b = 0 ∧ g.c = 0)) :
    ∀ k : ℕ, Nat.Coprime k (orderOf g) →
      IsConj g (g ^ k) ∨ IsConj g (g ^ k)⁻¹ := by
  intro k hk
  obtain ⟨v₀, hfix, hconj0⟩ := case4_conj_to_fixed g.v g.b g.c
  have hg_eq : g = ⟨g.v, 0, g.b, g.c⟩ := by ext <;> simp [ha]
  let g₁ : AffineWreath p r := ⟨v₀, 0, g.b, g.c⟩
  have hconj : IsConj g g₁ := by
    rw [hg_eq]
    exact hconj0
  have hord : orderOf g = orderOf g₁ := hconj.orderOf_eq
  rw [hord] at hk
  set bc : ZMod (p - 1) × ZMod (p - 1) := (g.b, g.c)
  have hq_dvd_pm1 : addOrderOf bc ∣ p - 1 := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    ext <;> simp [bc, nsmul_eq_mul]
  have hq_dvd_ord : addOrderOf bc ∣ orderOf g₁ := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    have h1 : g₁ ^ orderOf g₁ = 1 := pow_orderOf_eq_one g₁
    change (⟨v₀, 0, g.b, g.c⟩ : AffineWreath p r) ^ orderOf g₁ = 1 at h1
    rw [pow_case4 v₀ g.b g.c hfix (orderOf g₁)] at h1
    exact Prod.ext (congrArg AffineWreath.b h1) (congrArg AffineWreath.c h1)
  have hkq : Nat.Coprime k (addOrderOf bc) := hk.coprime_dvd_right hq_dvd_ord
  have hq46 : addOrderOf bc ∣ 4 ∨ addOrderOf bc ∣ 6 := by
    rcases hp_cut with h4 | h6
    · left; exact hq_dvd_pm1.trans h4
    · right; exact hq_dvd_pm1.trans h6
  have hbc_cases : k • bc = bc ∨ k • bc = -bc :=
    nsmul_eq_self_or_neg (coprime_dvd_four_or_six hq46 hkq)
  have hcase : IsConj g₁ (g₁ ^ k) ∨ IsConj g₁ (g₁ ^ k)⁻¹ := by
    by_cases hv₀ : v₀ = 0
    · rcases hbc_cases with hpos | hneg
      · left
        have hpow : g₁ ^ k = g₁ := by
          change (⟨v₀, 0, g.b, g.c⟩ : AffineWreath p r) ^ k = ⟨v₀, 0, g.b, g.c⟩
          rw [pow_case4 v₀ g.b g.c hfix k]
          ext
          · simp [hv₀]
          · simp
          · exact congrArg Prod.fst hpos
          · exact congrArg Prod.snd hpos
        rw [hpow]
      · right
        have hpow : g₁ ^ k = g₁⁻¹ := by
          change (⟨v₀, 0, g.b, g.c⟩ : AffineWreath p r) ^ k =
            (⟨v₀, 0, g.b, g.c⟩ : AffineWreath p r)⁻¹
          rw [pow_case4 v₀ g.b g.c hfix k]
          ext
          · simp [hv₀, act_zero_vec]
          · simp
          · simpa [nsmul_eq_mul] using congrArg Prod.fst hneg
          · simpa [nsmul_eq_mul] using congrArg Prod.snd hneg
        rw [hpow, inv_inv]
    · have hp_dvd : p ∣ orderOf g₁ := by
        have h1 : g₁ ^ orderOf g₁ = 1 := pow_orderOf_eq_one g₁
        change (⟨v₀, 0, g.b, g.c⟩ : AffineWreath p r) ^ orderOf g₁ = 1 at h1
        rw [pow_case4 v₀ g.b g.c hfix (orderOf g₁)] at h1
        have hv : ∃ i, v₀ i ≠ 0 := by
          by_contra h; push_neg at h; exact hv₀ (funext h)
        obtain ⟨i, hi⟩ := hv
        have hvi := congrArg (fun x : AffineWreath p r => x.v i) h1
        simp only [one_v, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hvi
        exact (ZMod.natCast_eq_zero_iff (orderOf g₁) p).mp ((mul_eq_zero.mp hvi).resolve_right hi)
      have hk_p : Nat.Coprime k p := hk.coprime_dvd_right hp_dvd
      have hk_ne : (k : ZMod p) ≠ 0 := by
        intro h0
        have hgcd : p ∣ Nat.gcd k p := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff k p).mp h0) dvd_rfl
        rw [hk_p.gcd_eq_one] at hgcd
        exact absurd (Nat.le_of_dvd one_pos hgcd) (not_le_of_gt hp.out.one_lt)
      rcases hbc_cases with hpos | hneg
      · left
        obtain ⟨d, hd⟩ := hprim (Units.mk0 (k : ZMod p) hk_ne)
        refine isConj_iff.mpr ⟨⟨0, 0, 0, d⟩, ?_⟩
        change (⟨0, 0, 0, d⟩ : AffineWreath p r) * g₁ *
            (⟨0, 0, 0, d⟩ : AffineWreath p r)⁻¹ = g₁ ^ k
        rw [conj_t2, pow_case4 v₀ g.b g.c hfix k]
        ext
        · simp [g₁, hd]
        · rfl
        · exact (congrArg Prod.fst hpos).symm
        · exact (congrArg Prod.snd hpos).symm
      · right
        have hnk_ne : -(k : ZMod p) ≠ 0 := neg_ne_zero.mpr hk_ne
        obtain ⟨d, hd⟩ := hprim (Units.mk0 (-(k : ZMod p)) hnk_ne)
        have hinv_eq : g₁⁻¹ = ⟨-v₀, 0, -g.b, -g.c⟩ := by
          apply inv_eq_of_mul_eq_one_right
          ext i
          · simp [g₁, act_neg_vec, hfix]
          · simp [g₁]
          · simp [g₁]
          · simp [g₁]
        have hconj_inv : IsConj g₁⁻¹ (g₁ ^ k) := by
          refine isConj_iff.mpr ⟨⟨0, 0, 0, d⟩, ?_⟩
          change (⟨0, 0, 0, d⟩ : AffineWreath p r) * g₁⁻¹ *
              (⟨0, 0, 0, d⟩ : AffineWreath p r)⁻¹ = g₁ ^ k
          rw [hinv_eq, conj_t2, pow_case4 v₀ g.b g.c hfix k]
          ext i
          · simp [g₁, hd]
          · rfl
          · exact (congrArg Prod.fst hneg).symm
          · exact (congrArg Prod.snd hneg).symm
        simpa using hconj_inv.inv
  rcases hcase with h1 | h2
  · left; exact hconj.trans (h1.trans (hconj.symm.pow k))
  · right; exact hconj.trans (h2.trans (hconj.symm.pow k).inv)

lemma isCut_case2 (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    (g : AffineWreath p r) (ha : g.a ≠ 0) (hb : g.b = 0) (hc : g.c = 0) :
    ∀ k : ℕ, Nat.Coprime k (orderOf g) →
      IsConj g (g ^ k) ∨ IsConj g (g ^ k)⁻¹ := by
  intro k hk
  left
  have hp_dvd : p ∣ orderOf g := by
    have h1 : g ^ orderOf g = 1 := pow_orderOf_eq_one g
    rw [pow_mem_P g hb hc (orderOf g)] at h1
    have ha' := congrArg AffineWreath.a h1
    simp only [one_a] at ha'
    exact (ZMod.natCast_eq_zero_iff (orderOf g) p).mp ((mul_eq_zero.mp ha').resolve_right ha)
  have hk_p : Nat.Coprime k p := hk.coprime_dvd_right hp_dvd
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro h0
    have hgcd : p ∣ Nat.gcd k p := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff k p).mp h0) dvd_rfl
    rw [hk_p.gcd_eq_one] at hgcd
    exact absurd (Nat.le_of_dvd one_pos hgcd) (not_le_of_gt hp.out.one_lt)
  obtain ⟨d, hd⟩ := hprim (Units.mk0 (k : ZMod p) hk_ne)
  have hka : (k : ZMod p) * g.a ≠ 0 := mul_ne_zero hk_ne ha
  let v_k : ZMod p → ZMod p := fun i => ∑ j ∈ Finset.range k, g.v (i - (j : ZMod p) * g.a)
  have hsum_vk : ∑ i, v_k i = (k : ZMod p) * ∑ i, g.v i := by
    simp only [v_k]
    rw [Finset.sum_comm]
    have hshift : ∀ j : ℕ, ∑ i : ZMod p, g.v (i - (j : ZMod p) * g.a) = ∑ i, g.v i := by
      intro j
      exact Fintype.sum_equiv (Equiv.subRight ((j : ZMod p) * g.a))
        (fun i => g.v (i - (j : ZMod p) * g.a)) g.v (fun _ => rfl)
    simp [hshift]
  have hsum_diff : ∑ i, (v_k - act r 0 d d g.v) i = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum_vk, sum_act_t1t2, hd]
    simp
  obtain ⟨w, hw⟩ := exists_preimage_shift (r := r) hka hsum_diff
  have h1 : IsConj g ⟨act r 0 d d g.v, (k : ZMod p) * g.a, 0, 0⟩ := by
    refine isConj_iff.mpr ⟨⟨0, 0, d, d⟩, ?_⟩
    have hg_eq : g = ⟨g.v, g.a, 0, 0⟩ := by ext <;> simp [hb, hc]
    rw [hg_eq, conj_t1t2_case2]
    ext <;> simp [hd]
  have h2 : IsConj ⟨act r 0 d d g.v, (k : ZMod p) * g.a, 0, 0⟩ (g ^ k) := by
    refine isConj_iff.mpr ⟨⟨w, 0, 0, 0⟩, ?_⟩
    rw [conj_V, pow_mem_P g hb hc k, hw]
    ext i
    · simp [v_k]
    · rfl
    · rfl
    · rfl
  exact h1.trans h2

lemma isCut_case3 (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    (hp_cut : (p - 1) ∣ 4 ∨ (p - 1) ∣ 6)
    (g : AffineWreath p r) (ha : g.a ≠ 0) (hb : g.b = 0) (hc : g.c ≠ 0) :
    ∀ k : ℕ, Nat.Coprime k (orderOf g) →
      IsConj g (g ^ k) ∨ IsConj g (g ^ k)⁻¹ := by
  intro k hk
  have hrc_ne : ((rpow r g.c : (ZMod p)ˣ) : ZMod p) ≠ 1 := by
    intro h1
    exact hc ((rpow_injective hprim) (by rw [rpow_zero]; exact Units.ext h1))
  have hconj0 := case3_conj_to_zero g.v g.a g.c hrc_ne
  have hg_eq : g = ⟨g.v, g.a, 0, g.c⟩ := by ext <;> simp [hb]
  let g₁ : AffineWreath p r := ⟨0, g.a, 0, g.c⟩
  have hconj : IsConj g g₁ := by
    rw [hg_eq]
    exact hconj0
  have hord : orderOf g = orderOf g₁ := hconj.orderOf_eq
  rw [hord] at hk
  have hp_dvd : p ∣ orderOf g₁ := by
    have h1 : g₁ ^ orderOf g₁ = 1 := pow_orderOf_eq_one g₁
    change (⟨0, g.a, 0, g.c⟩ : AffineWreath p r) ^ orderOf g₁ = 1 at h1
    rw [pow_case3 g.a g.c (orderOf g₁)] at h1
    have ha' := congrArg AffineWreath.a h1
    simp only [one_a] at ha'
    exact (ZMod.natCast_eq_zero_iff (orderOf g₁) p).mp ((mul_eq_zero.mp ha').resolve_right ha)
  have hq_dvd_pm1 : addOrderOf g.c ∣ p - 1 := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hq_dvd_ord : addOrderOf g.c ∣ orderOf g₁ := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    have h1 : g₁ ^ orderOf g₁ = 1 := pow_orderOf_eq_one g₁
    change (⟨0, g.a, 0, g.c⟩ : AffineWreath p r) ^ orderOf g₁ = 1 at h1
    rw [pow_case3 g.a g.c (orderOf g₁)] at h1
    exact congrArg AffineWreath.c h1
  have hk_p : Nat.Coprime k p := hk.coprime_dvd_right hp_dvd
  have hk_q : Nat.Coprime k (addOrderOf g.c) := hk.coprime_dvd_right hq_dvd_ord
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro h0
    have hgcd : p ∣ Nat.gcd k p := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff k p).mp h0) dvd_rfl
    rw [hk_p.gcd_eq_one] at hgcd
    exact absurd (Nat.le_of_dvd one_pos hgcd) (not_le_of_gt hp.out.one_lt)
  have hq46 : addOrderOf g.c ∣ 4 ∨ addOrderOf g.c ∣ 6 := by
    rcases hp_cut with h4 | h6
    · left; exact hq_dvd_pm1.trans h4
    · right; exact hq_dvd_pm1.trans h6
  have hcase : IsConj g₁ (g₁ ^ k) ∨ IsConj g₁ (g₁ ^ k)⁻¹ := by
    rcases nsmul_eq_self_or_neg (coprime_dvd_four_or_six hq46 hk_q) with hpos | hneg
    · left
      obtain ⟨d, hd⟩ := hprim (Units.mk0 (k : ZMod p) hk_ne)
      refine isConj_iff.mpr ⟨⟨0, 0, d, 0⟩, ?_⟩
      change (⟨0, 0, d, 0⟩ : AffineWreath p r) * g₁ *
          (⟨0, 0, d, 0⟩ : AffineWreath p r)⁻¹ = g₁ ^ k
      rw [conj_t1_case3, pow_case3]
      ext
      · rfl
      · simp [g₁, hd]
      · rfl
      · simp [g₁, hpos]
    · right
      have hnk_ne : -(k : ZMod p) ≠ 0 := neg_ne_zero.mpr hk_ne
      obtain ⟨d, hd⟩ := hprim (Units.mk0 (-(k : ZMod p)) hnk_ne)
      have hinv_eq : g₁⁻¹ = ⟨0, -g.a, 0, -g.c⟩ := by
        apply inv_eq_of_mul_eq_one_right
        ext <;> simp [g₁, act_zero_vec]
      have hconj_inv : IsConj g₁⁻¹ (g₁ ^ k) := by
        refine isConj_iff.mpr ⟨⟨0, 0, d, 0⟩, ?_⟩
        change (⟨0, 0, d, 0⟩ : AffineWreath p r) * g₁⁻¹ *
            (⟨0, 0, d, 0⟩ : AffineWreath p r)⁻¹ = g₁ ^ k
        rw [hinv_eq, conj_t1_case3, pow_case3]
        ext
        · rfl
        · simp [hd]
        · rfl
        · simp [hneg]
      simpa using hconj_inv.inv
  rcases hcase with h1 | h2
  · left; exact hconj.trans (h1.trans (hconj.symm.pow k))
  · right; exact hconj.trans (h2.trans (hconj.symm.pow k).inv)

lemma isCut_of_a_zero (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    (hp_cut : (p - 1) ∣ 4 ∨ (p - 1) ∣ 6)
    (g : AffineWreath p r) (ha : g.a = 0) :
    ∀ k : ℕ, Nat.Coprime k (orderOf g) →
      IsConj g (g ^ k) ∨ IsConj g (g ^ k)⁻¹ := by
  intro k hk
  by_cases hbc : g.b = 0 ∧ g.c = 0
  · exact isCut_case1 hprim g ha hbc.1 hbc.2 k hk
  · exact isCut_case4 hprim hp_cut g ha hbc k hk

lemma isCut_of_b_zero (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    (hp_cut : (p - 1) ∣ 4 ∨ (p - 1) ∣ 6)
    (g : AffineWreath p r) (hb : g.b = 0) :
    ∀ k : ℕ, Nat.Coprime k (orderOf g) →
      IsConj g (g ^ k) ∨ IsConj g (g ^ k)⁻¹ := by
  intro k hk
  by_cases ha : g.a = 0
  · by_cases hc : g.c = 0
    · exact isCut_case1 hprim g ha hb hc k hk
    · exact isCut_case4 hprim hp_cut g ha (by rintro ⟨_, hc0⟩; exact hc hc0) k hk
  · by_cases hc : g.c = 0
    · exact isCut_case2 hprim g ha hb hc k hk
    · exact isCut_case3 hprim hp_cut g ha hb hc k hk

theorem isCutGroup_of_primitiveRoot
    (hprim : ∀ u : (ZMod p)ˣ, ∃ d : ZMod (p - 1), rpow r d = u)
    (hp_cut : (p - 1) ∣ 4 ∨ (p - 1) ∣ 6) :
    IsCutGroup (AffineWreath p r) := by
  intro g y hgy
  obtain ⟨k, hk, rfl⟩ := exists_coprime_pow_of_zpowers_eq hgy
  by_cases hb : g.b = 0
  · exact isCut_of_b_zero hprim hp_cut g hb k hk
  · have hb' : ((rpow r g.b : (ZMod p)ˣ) : ZMod p) ≠ 1 := by
      intro h1
      exact hb ((rpow_injective hprim) (by rw [rpow_zero]; exact Units.ext h1))
    obtain ⟨v', hconj⟩ := conj_s_elim_a g hb'
    let g₀ : AffineWreath p r := ⟨v', 0, g.b, g.c⟩
    have ha0 : g₀.a = 0 := rfl
    have hord : orderOf g = orderOf g₀ := hconj.orderOf_eq
    have hk₀ : Nat.Coprime k (orderOf g₀) := by simpa [hord] using hk
    rcases isCut_of_a_zero hprim hp_cut g₀ ha0 k hk₀ with h1 | h2
    · left; exact hconj.trans (h1.trans (hconj.symm.pow k))
    · right; exact hconj.trans (h2.trans (hconj.symm.pow k).inv)

end AffineWreath

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def r5 : (ZMod 5)ˣ := Units.mkOfMulEqOne 2 3 (by decide)
def r7 : (ZMod 7)ˣ := Units.mkOfMulEqOne 3 5 (by decide)

lemma r5_prim : ∀ u : (ZMod 5)ˣ, ∃ d : ZMod 4, rpow r5 d = u := by decide
lemma r7_prim : ∀ u : (ZMod 7)ˣ, ∃ d : ZMod 6, rpow r7 d = u := by decide

/-- Counterexample `G_5` for `p = 5` (order 250,000, `exp O_5(G_5) = 25`). -/
abbrev G5 := AffineWreath 5 r5

/-- Counterexample `G_7` for `p = 7` (order 207,532,836, `exp O_7(G_7) = 49`). -/
abbrev G7 := AffineWreath 7 r7

theorem card_G5 : Fintype.card G5 = 250000 := by
  rw [AffineWreath.card_eq]; norm_num

theorem card_G7 : Fintype.card G7 = 207532836 := by
  rw [AffineWreath.card_eq]; norm_num

theorem isCutGroup_G5 : IsCutGroup G5 :=
  AffineWreath.isCutGroup_of_primitiveRoot r5_prim (Or.inl dvd_rfl)

theorem isCutGroup_G7 : IsCutGroup G7 :=
  AffineWreath.isCutGroup_of_primitiveRoot r7_prim (Or.inr dvd_rfl)

theorem kourovka_20_4c_refuted_p5 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Fintype.card G = 250000 ∧
      Group.IsSolvable G ∧
      IsCutGroup G ∧
      ∃ P : Subgroup G,
        P.Normal ∧
        IsPGroup 5 P ∧
        (∀ N : Subgroup G, N.Normal → IsPGroup 5 N → N ≤ P) ∧
        Monoid.exponent P = 25 ∧
        ¬ (Monoid.exponent P ∣ 5) :=
  ⟨G5, inferInstance, inferInstance, card_G5, inferInstance, isCutGroup_G5,
    AffineWreath.P r5, AffineWreath.normal_P r5, AffineWreath.isPGroup_P r5,
    fun N _ hN => AffineWreath.le_P_of_isPGroup r5 N hN,
    by simpa using AffineWreath.exponent_P r5,
    AffineWreath.not_exponent_P_dvd_prime r5⟩

theorem kourovka_20_4c_refuted_p7 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Fintype.card G = 207532836 ∧
      Group.IsSolvable G ∧
      IsCutGroup G ∧
      ∃ P : Subgroup G,
        P.Normal ∧
        IsPGroup 7 P ∧
        (∀ N : Subgroup G, N.Normal → IsPGroup 7 N → N ≤ P) ∧
        Monoid.exponent P = 49 ∧
        ¬ (Monoid.exponent P ∣ 7) :=
  ⟨G7, inferInstance, inferInstance, card_G7, inferInstance, isCutGroup_G7,
    AffineWreath.P r7, AffineWreath.normal_P r7, AffineWreath.isPGroup_P r7,
    fun N _ hN => AffineWreath.le_P_of_isPGroup r7 N hN,
    by simpa using AffineWreath.exponent_P r7,
    AffineWreath.not_exponent_P_dvd_prime r7⟩

/-- Unified top-level formal refutation of Kourovka Notebook Problem 20.4(c) for both p = 5 and p = 7. -/
theorem kourovka_20_4c_refuted_both :
    ∀ p ∈ ({5, 7} : Finset ℕ),
      ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        Group.IsSolvable G ∧
        IsCutGroup G ∧
        ∃ P : Subgroup G,
          P.Normal ∧
          IsPGroup p P ∧
          (∀ N : Subgroup G, N.Normal → IsPGroup p N → N ≤ P) ∧
          Monoid.exponent P = p ^ 2 ∧
          ¬ (Monoid.exponent P ∣ p) := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · obtain ⟨G, hGrp, hFin, _, hsol, hcut, P, hnorm, hpgrp, hmax, hexp, hndvd⟩ :=
      kourovka_20_4c_refuted_p5
    exact ⟨G, hGrp, hFin, hsol, hcut, P, hnorm, hpgrp, hmax, hexp, hndvd⟩
  · obtain ⟨G, hGrp, hFin, _, hsol, hcut, P, hnorm, hpgrp, hmax, hexp, hndvd⟩ :=
      kourovka_20_4c_refuted_p7
    exact ⟨G, hGrp, hFin, hsol, hcut, P, hnorm, hpgrp, hmax, hexp, hndvd⟩

#print axioms kourovka_20_4c_refuted_p5
#print axioms kourovka_20_4c_refuted_p7
#print axioms kourovka_20_4c_refuted_both

end Kourovka204c
