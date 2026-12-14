import Kourovka204c.Defs

namespace Kourovka204c.AffineWreath

variable {p : ℕ} [hp : Fact p.Prime] {r : (ZMod p)ˣ}

/-- Equivalence `P r ≃ (ZMod p → ZMod p) × ZMod p`. -/
def equivP (r : (ZMod p)ˣ) : P r ≃ (ZMod p → ZMod p) × ZMod p where
  toFun x := (x.1.v, x.1.a)
  invFun y := ⟨⟨y.1, y.2, 0, 0⟩, (mem_P_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    have hx := (mem_P_iff x.1).mp x.2
    ext <;> simp [hx.1, hx.2]
  right_inv _ := rfl

instance instFintypeP (r : (ZMod p)ˣ) : Fintype (P r) :=
  Fintype.ofEquiv _ (equivP r).symm

theorem card_P (r : (ZMod p)ˣ) : Fintype.card (P r) = p ^ (p + 1) := by
  rw [Fintype.card_congr (equivP r)]
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
  ring

theorem isPGroup_P (r : (ZMod p)ˣ) : IsPGroup p (P r) :=
  IsPGroup.of_card (by simpa [Nat.card_eq_fintype_card] using card_P r)

lemma natCast_prime_zmod_sub_one (p : ℕ) [hp : Fact p.Prime] :
    ((p : ℕ) : ZMod (p - 1)) = 1 := by
  have h : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  calc
    ((p : ℕ) : ZMod (p - 1)) = (((p - 1) + 1 : ℕ) : ZMod (p - 1)) :=
      congrArg (fun n : ℕ => (n : ZMod (p - 1))) h
    _ = ((p - 1 : ℕ) : ZMod (p - 1)) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    _ = 1 := by rw [ZMod.natCast_self, zero_add]

/-- Every `p`-subgroup of `G_p` is contained in `P r`; hence `P r = O_p(G_p)`. -/
theorem le_P_of_isPGroup (r : (ZMod p)ˣ) (N : Subgroup (AffineWreath p r))
    (hN : IsPGroup p N) : N ≤ P r := by
  intro g hg
  obtain ⟨k, hk⟩ := hN ⟨g, hg⟩
  have hgp : g ^ (p ^ k) = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  have hproj : (projT r) (g ^ (p ^ k)) = 1 := by rw [hgp, map_one]
  rw [map_pow] at hproj
  have hb : (p ^ k) • g.b = 0 := by
    have := congrArg (fun x => Multiplicative.toAdd x.1) hproj
    simpa [projT] using this
  have hc : (p ^ k) • g.c = 0 := by
    have := congrArg (fun x => Multiplicative.toAdd x.2) hproj
    simpa [projT] using this
  have hpk : ((p ^ k : ℕ) : ZMod (p - 1)) = 1 := by
    rw [Nat.cast_pow, natCast_prime_zmod_sub_one, one_pow]
  rw [nsmul_eq_mul, hpk, one_mul] at hb hc
  exact (mem_P_iff g).mpr ⟨hb, hc⟩

/-- Exact power formula for elements in `P r`. -/
lemma pow_mem_P (g : AffineWreath p r) (hb : g.b = 0) (hc : g.c = 0) (k : ℕ) :
    g ^ k = ⟨fun i => ∑ j ∈ Finset.range k, g.v (i - (j : ZMod p) * g.a),
      (k : ZMod p) * g.a, 0, 0⟩ := by
  induction k with
  | zero =>
    ext i <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i
    · simp only [mul_v, Pi.add_apply, act, rpow_zero, Units.val_one, one_mul, neg_zero,
        Finset.sum_range_succ]
    · simp only [mul_a, rpow_zero, Units.val_one, one_mul, Nat.cast_succ]; ring
    · simp [hb]
    · simp [hc]

lemma sum_range_prime_zmod (f : ZMod p → ZMod p) :
    ∑ j ∈ Finset.range p, f (j : ZMod p) = ∑ t : ZMod p, f t := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j : ZMod (n + 1))) (n + 1)]
  refine Fintype.sum_equiv (ZMod.finEquiv (n + 1)) _ _ (fun x => ?_)
  have hx : ((x : ℕ) : ZMod (n + 1)) = ZMod.finEquiv (n + 1) x := by
    let a : ZMod (n + 1) := x
    have h1 : ((x : ℕ) : ZMod (n + 1)) = ((ZMod.val a : ℕ) : ZMod (n + 1)) := by rfl
    have h2 : ((ZMod.val a : ℕ) : ZMod (n + 1)) = a := ZMod.natCast_zmod_val a
    have h3 : a = ZMod.finEquiv (n + 1) x := by rfl
    exact h1.trans (h2.trans h3)
  exact congrArg f hx

lemma pow_prime_of_a_eq_zero (g : AffineWreath p r) (ha : g.a = 0) (hb : g.b = 0) (hc : g.c = 0) :
    g ^ p = 1 := by
  rw [pow_mem_P g hb hc p]
  ext i
  · simp [ha]
  · simp [ha]
  · rfl
  · rfl

lemma pow_prime_of_a_ne_zero (g : AffineWreath p r) (ha : g.a ≠ 0) (hb : g.b = 0) (hc : g.c = 0) :
    g ^ p = ⟨fun _ => ∑ t : ZMod p, g.v t, 0, 0, 0⟩ := by
  rw [pow_mem_P g hb hc p]
  ext i
  · change (∑ j ∈ Finset.range p, g.v (i - (j : ZMod p) * g.a)) = ∑ t : ZMod p, g.v t
    rw [sum_range_prime_zmod (fun t => g.v (i - t * g.a))]
    let e : ZMod p ≃ ZMod p := (Equiv.mulRight₀ g.a ha).trans (Equiv.subLeft i)
    exact Fintype.sum_equiv e (fun j => g.v (i - j * g.a)) (fun t => g.v t) (fun _ => rfl)
  · simp
  · rfl
  · rfl

lemma pow_prime_sq_eq_one (x : P r) : x ^ (p ^ 2) = 1 := by
  have hx := (mem_P_iff x.1).mp x.2
  apply Subtype.ext
  change x.1 ^ (p ^ 2) = 1
  rw [sq, pow_mul]
  by_cases ha : x.1.a = 0
  · rw [pow_prime_of_a_eq_zero x.1 ha hx.1 hx.2, one_pow]
  · rw [pow_prime_of_a_ne_zero x.1 ha hx.1 hx.2]
    exact pow_prime_of_a_eq_zero _ rfl rfl rfl

/-- Witness element `z = (e_0, s) ∈ P r` of exact order `p^2`. -/
def witnessZ (r : (ZMod p)ˣ) : P r :=
  ⟨⟨Pi.single 0 1, 1, 0, 0⟩, (mem_P_iff _).mpr ⟨rfl, rfl⟩⟩

theorem orderOf_witnessZ (r : (ZMod p)ˣ) : orderOf (witnessZ r) = p ^ 2 := by
  have hnot : ¬ (witnessZ r) ^ p ^ 1 = 1 := by
    intro h
    have h' : (witnessZ r) ^ p = 1 := by simpa using h
    have hv : ((witnessZ r).1 ^ p).v 0 = 0 := by
      simpa using congrArg (fun x : P r => x.1.v 0) h'
    have hp1 := pow_prime_of_a_ne_zero (witnessZ r).1 one_ne_zero rfl rfl
    rw [hp1] at hv
    have hsum : ∑ t : ZMod p, ((witnessZ r).1).v t = 1 := by
      simp [witnessZ]
    rw [hsum] at hv
    exact one_ne_zero hv
  have hfin : (witnessZ r) ^ p ^ (1 + 1) = 1 := by
    simpa using pow_prime_sq_eq_one (witnessZ r)
  simpa using orderOf_eq_prime_pow (p := p) (n := 1) hnot hfin

theorem exponent_P (r : (ZMod p)ˣ) : Monoid.exponent (P r) = p ^ 2 := by
  apply Nat.dvd_antisymm
  · exact Monoid.exponent_dvd_of_forall_pow_eq_one (fun x => pow_prime_sq_eq_one x)
  · rw [← orderOf_witnessZ r]
    exact Monoid.order_dvd_exponent (witnessZ r)

theorem not_exponent_P_dvd_prime (r : (ZMod p)ˣ) : ¬ (Monoid.exponent (P r) ∣ p) := by
  rw [exponent_P]
  intro h
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.out.pos h
  have h1 : p * p ≤ p * 1 := by simpa [sq] using hle
  have h2 : p ≤ 1 := Nat.le_of_mul_le_mul_left h1 hp.out.pos
  exact absurd h2 (not_le_of_gt hp.out.one_lt)

end Kourovka204c.AffineWreath
