import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace Kourovka204c

/-- Standard definition of a cut (inverse semi-rational) group:
whenever two elements generate the same cyclic subgroup, they are conjugate up to inversion. -/
def IsCutGroup (G : Type*) [Group G] : Prop :=
  ∀ x y : G, Subgroup.zpowers x = Subgroup.zpowers y → IsConj x y ∨ IsConj x y⁻¹

/-- Standard definition of a rational group. -/
def IsRationalGroup (G : Type*) [Group G] : Prop :=
  ∀ x y : G, Subgroup.zpowers x = Subgroup.zpowers y → IsConj x y

instance instNeZeroPrimeSubOne (p : ℕ) [hp : Fact p.Prime] : NeZero (p - 1) :=
  ⟨Nat.sub_ne_zero_of_lt hp.out.one_lt⟩

/-- Raising a unit `r : (ZMod p)ˣ` to an exponent in `ZMod (p - 1)`. -/
def rpow {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) (b : ZMod (p - 1)) : (ZMod p)ˣ :=
  r ^ b.val

lemma rpow_pow_sub_one {p : ℕ} [hp : Fact p.Prime] (r : (ZMod p)ˣ) :
    r ^ (p - 1) = 1 := by
  ext
  simpa using ZMod.pow_card_sub_one_eq_one (Units.ne_zero r)

lemma pow_mod_sub_one {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) (n : ℕ) :
    r ^ (n % (p - 1)) = r ^ n := by
  have h := Nat.div_add_mod n (p - 1)
  conv_rhs => rw [← h, pow_add, pow_mul, rpow_pow_sub_one, one_pow, one_mul]

@[simp] lemma rpow_zero {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) :
    rpow r 0 = 1 := by
  simp [rpow]

lemma rpow_add {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) (b₁ b₂ : ZMod (p - 1)) :
    rpow r (b₁ + b₂) = rpow r b₁ * rpow r b₂ := by
  simp only [rpow, ZMod.val_add, pow_mod_sub_one, pow_add]

lemma rpow_neg {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) (b : ZMod (p - 1)) :
    rpow r (-b) = (rpow r b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← rpow_add, add_neg_cancel, rpow_zero]

lemma rpow_natCast {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) (n : ℕ) :
    rpow r (n : ZMod (p - 1)) = r ^ n := by
  simp only [rpow, ZMod.val_natCast, pow_mod_sub_one]

/-- Linear action of `h = s^a t_1^b t_2^c` on `V = (ZMod p → ZMod p)`. -/
def act {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ)
    (a : ZMod p) (b c : ZMod (p - 1)) (v : ZMod p → ZMod p) : ZMod p → ZMod p :=
  fun i => ((rpow r c : (ZMod p)ˣ) : ZMod p) * v (((rpow r (-b) : (ZMod p)ˣ) : ZMod p) * (i - a))

lemma act_zero_vec {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ)
    (a : ZMod p) (b c : ZMod (p - 1)) :
    act r a b c 0 = 0 := by
  ext i; simp [act]

lemma act_add_vec {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ)
    (a : ZMod p) (b c : ZMod (p - 1)) (v₁ v₂ : ZMod p → ZMod p) :
    act r a b c (v₁ + v₂) = act r a b c v₁ + act r a b c v₂ := by
  ext i; simp [act, mul_add]

lemma act_neg_vec {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ)
    (a : ZMod p) (b c : ZMod (p - 1)) (v : ZMod p → ZMod p) :
    act r a b c (-v) = -act r a b c v := by
  ext i; simp [act]

lemma act_sub_vec {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ)
    (a : ZMod p) (b c : ZMod (p - 1)) (v₁ v₂ : ZMod p → ZMod p) :
    act r a b c (v₁ - v₂) = act r a b c v₁ - act r a b c v₂ := by
  ext i; simp [act, mul_sub]

lemma act_smul_vec {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ)
    (a : ZMod p) (b c : ZMod (p - 1)) (α : ZMod p) (v : ZMod p → ZMod p) :
    act r a b c (α • v) = α • act r a b c v := by
  ext i; simp [act]; ring

lemma act_one {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) (v : ZMod p → ZMod p) :
    act r 0 0 0 v = v := by
  ext i; simp [act]

lemma act_comp {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ)
    (a₁ a₂ : ZMod p) (b₁ b₂ c₁ c₂ : ZMod (p - 1)) (v : ZMod p → ZMod p) :
    act r a₁ b₁ c₁ (act r a₂ b₂ c₂ v) =
      act r (a₁ + ((rpow r b₁ : (ZMod p)ˣ) : ZMod p) * a₂) (b₁ + b₂) (c₁ + c₂) v := by
  ext i
  simp only [act, rpow_add, Units.val_mul, neg_add]
  have hcancel :
      ((rpow r (-b₁) : (ZMod p)ˣ) : ZMod p) * ((rpow r b₁ : (ZMod p)ˣ) : ZMod p) = 1 := by
    rw [← Units.val_mul, ← rpow_add, neg_add_cancel, rpow_zero, Units.val_one]
  have hidx :
      ((rpow r (-b₂) : (ZMod p)ˣ) : ZMod p) *
        (((rpow r (-b₁) : (ZMod p)ˣ) : ZMod p) * (i - a₁) - a₂) =
      ((rpow r (-b₁) : (ZMod p)ˣ) : ZMod p) * ((rpow r (-b₂) : (ZMod p)ˣ) : ZMod p) *
        (i - (a₁ + ((rpow r b₁ : (ZMod p)ˣ) : ZMod p) * a₂)) := by
    calc
      ((rpow r (-b₂) : (ZMod p)ˣ) : ZMod p) *
          (((rpow r (-b₁) : (ZMod p)ˣ) : ZMod p) * (i - a₁) - a₂)
        = ((rpow r (-b₁) : (ZMod p)ˣ) : ZMod p) * ((rpow r (-b₂) : (ZMod p)ˣ) : ZMod p) *
            (i - a₁) - ((rpow r (-b₂) : (ZMod p)ˣ) : ZMod p) * 1 * a₂ := by ring
      _ = ((rpow r (-b₁) : (ZMod p)ˣ) : ZMod p) * ((rpow r (-b₂) : (ZMod p)ˣ) : ZMod p) *
            (i - a₁) -
          ((rpow r (-b₂) : (ZMod p)ˣ) : ZMod p) *
            (((rpow r (-b₁) : (ZMod p)ˣ) : ZMod p) * ((rpow r b₁ : (ZMod p)ˣ) : ZMod p)) * a₂ := by
        rw [hcancel]
      _ = ((rpow r (-b₁) : (ZMod p)ˣ) : ZMod p) * ((rpow r (-b₂) : (ZMod p)ˣ) : ZMod p) *
            (i - (a₁ + ((rpow r b₁ : (ZMod p)ˣ) : ZMod p) * a₂)) := by ring
  rw [hidx]
  ring

/-- The affine wreath product `G_p = (C_p wr C_p) ⋊ (C_{p-1} × C_{p-1})`. -/
@[ext]
structure AffineWreath (p : ℕ) [Fact p.Prime] (r : (ZMod p)ˣ) where
  v : ZMod p → ZMod p
  a : ZMod p
  b : ZMod (p - 1)
  c : ZMod (p - 1)

namespace AffineWreath

variable {p : ℕ} [hp : Fact p.Prime] {r : (ZMod p)ˣ}

instance : One (AffineWreath p r) := ⟨⟨0, 0, 0, 0⟩⟩

instance : Mul (AffineWreath p r) :=
  ⟨fun g₁ g₂ =>
    ⟨g₁.v + act r g₁.a g₁.b g₁.c g₂.v,
      g₁.a + ((rpow r g₁.b : (ZMod p)ˣ) : ZMod p) * g₂.a,
      g₁.b + g₂.b,
      g₁.c + g₂.c⟩⟩

instance : Inv (AffineWreath p r) :=
  ⟨fun g =>
    let a' := -(((rpow r (-g.b) : (ZMod p)ˣ) : ZMod p) * g.a)
    ⟨-(act r a' (-g.b) (-g.c) g.v), a', -g.b, -g.c⟩⟩

@[simp] lemma one_v : (1 : AffineWreath p r).v = 0 := rfl
@[simp] lemma one_a : (1 : AffineWreath p r).a = 0 := rfl
@[simp] lemma one_b : (1 : AffineWreath p r).b = 0 := rfl
@[simp] lemma one_c : (1 : AffineWreath p r).c = 0 := rfl

@[simp] lemma mul_v (g₁ g₂ : AffineWreath p r) :
    (g₁ * g₂).v = g₁.v + act r g₁.a g₁.b g₁.c g₂.v := rfl
@[simp] lemma mul_a (g₁ g₂ : AffineWreath p r) :
    (g₁ * g₂).a = g₁.a + ((rpow r g₁.b : (ZMod p)ˣ) : ZMod p) * g₂.a := rfl
@[simp] lemma mul_b (g₁ g₂ : AffineWreath p r) : (g₁ * g₂).b = g₁.b + g₂.b := rfl
@[simp] lemma mul_c (g₁ g₂ : AffineWreath p r) : (g₁ * g₂).c = g₁.c + g₂.c := rfl

@[simp] lemma inv_v (g : AffineWreath p r) :
    g⁻¹.v = -(act r (-(((rpow r (-g.b) : (ZMod p)ˣ) : ZMod p) * g.a)) (-g.b) (-g.c) g.v) := rfl
@[simp] lemma inv_a (g : AffineWreath p r) :
    g⁻¹.a = -(((rpow r (-g.b) : (ZMod p)ˣ) : ZMod p) * g.a) := rfl
@[simp] lemma inv_b (g : AffineWreath p r) : g⁻¹.b = -g.b := rfl
@[simp] lemma inv_c (g : AffineWreath p r) : g⁻¹.c = -g.c := rfl

instance : Group (AffineWreath p r) where
  mul_assoc g₁ g₂ g₃ := by
    ext
    · simp only [mul_v, mul_a, mul_b, mul_c, act_add_vec, act_comp, add_assoc]
    · simp only [mul_a, mul_b, rpow_add, Units.val_mul]; ring
    · simp only [mul_b, add_assoc]
    · simp only [mul_c, add_assoc]
  one_mul g := by
    ext
    · simp [act_one]
    · simp
    · simp
    · simp
  mul_one g := by
    ext
    · simp [act_zero_vec]
    · simp
    · simp
    · simp
  inv_mul_cancel g := by
    ext
    · simp only [mul_v, inv_v, inv_a, inv_b, inv_c]
      exact neg_add_cancel _
    · simp
    · simp
    · simp

/-- Equivalence with the underlying Cartesian product for cardinality computation. -/
def equivProd (p : ℕ) [Fact p.Prime] (r : (ZMod p)ˣ) :
    AffineWreath p r ≃ (ZMod p → ZMod p) × ZMod p × ZMod (p - 1) × ZMod (p - 1) where
  toFun g := (g.v, g.a, g.b, g.c)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (p : ℕ) [Fact p.Prime] (r : (ZMod p)ˣ) : Fintype (AffineWreath p r) :=
  Fintype.ofEquiv _ (equivProd p r).symm

theorem card_eq (p : ℕ) [Fact p.Prime] (r : (ZMod p)ˣ) :
    Fintype.card (AffineWreath p r) = p ^ (p + 1) * (p - 1) ^ 2 := by
  rw [Fintype.card_congr (equivProd p r)]
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
  ring

/-- Projection onto the abelian torus quotient `C_{p-1} × C_{p-1}`. -/
def projT (r : (ZMod p)ˣ) :
    AffineWreath p r →* Multiplicative (ZMod (p - 1)) × Multiplicative (ZMod (p - 1)) where
  toFun g := (Multiplicative.ofAdd g.b, Multiplicative.ofAdd g.c)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The normal Sylow `p`-subgroup `P = V ⋊ ⟨s⟩ ≅ C_p wr C_p`. -/
def P (r : (ZMod p)ˣ) : Subgroup (AffineWreath p r) := (projT r).ker

lemma mem_P_iff (g : AffineWreath p r) : g ∈ P r ↔ g.b = 0 ∧ g.c = 0 := by
  change (Multiplicative.ofAdd g.b, Multiplicative.ofAdd g.c) =
    (Multiplicative.ofAdd 0, Multiplicative.ofAdd 0) ↔ g.b = 0 ∧ g.c = 0
  simp [Prod.mk.injEq]

instance normal_P (r : (ZMod p)ˣ) : (P r).Normal := (projT r).normal_ker

/-- Projection `P →* C_p` with abelian kernel `V`. -/
def projS (r : (ZMod p)ˣ) : P r →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd x.1.a
  map_one' := rfl
  map_mul' x y := by
    have hxb : x.1.b = 0 := ((mem_P_iff x.1).mp x.2).1
    change Multiplicative.ofAdd (x.1.a + ((rpow r x.1.b : (ZMod p)ˣ) : ZMod p) * y.1.a) =
      Multiplicative.ofAdd (x.1.a + y.1.a)
    simp [hxb]

instance commGroup_ker_projS (r : (ZMod p)ˣ) : CommGroup (projS r).ker :=
  { (inferInstance : Group (projS r).ker) with
    mul_comm := fun x y => by
      have hxa : x.1.1.a = 0 := x.2
      have hya : y.1.1.a = 0 := y.2
      have hxb : x.1.1.b = 0 := ((mem_P_iff x.1.1).mp x.1.2).1
      have hxc : x.1.1.c = 0 := ((mem_P_iff x.1.1).mp x.1.2).2
      have hyb : y.1.1.b = 0 := ((mem_P_iff y.1.1).mp y.1.2).1
      have hyc : y.1.1.c = 0 := ((mem_P_iff y.1.1).mp y.1.2).2
      apply Subtype.ext
      apply Subtype.ext
      ext
      · simp [hxa, hya, hxb, hxc, hyb, hyc, act_one, add_comm]
      · simp [hxa, hya, hxb, hyb]
      · simp [hxb, hyb]
      · simp [hxc, hyc] }

theorem isSolvable_P (r : (ZMod p)ˣ) : Group.IsSolvable (P r) :=
  Group.isSolvable_of_ker_le_range (projS r).ker.subtype (projS r) (by simp)

instance isSolvable (r : (ZMod p)ˣ) : Group.IsSolvable (AffineWreath p r) := by
  haveI : Group.IsSolvable (P r) := isSolvable_P r
  exact Group.isSolvable_of_ker_le_range (P r).subtype (projT r) (by
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩)

end AffineWreath

end Kourovka204c
