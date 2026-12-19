module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Leading coefficients at a discrete place. A zero coefficient is allowed. -/
@[expose] public section
noncomputable section
namespace Tilt

structure Place (F : Type) [Field F] where
  O : Subring F
  k : Type
  [fld : Field k]
  [chr : CharZero k]
  red : O →+* k
  pi : F
  nz : pi ≠ 0
  p : O
  coe_p : (p : F) = pi
  p_zero : red p = 0
  factor : ∀ u : O, red u = 0 → ∃ v : O, u = p * v
  recip : ∀ u : O, red u ≠ 0 → ∃ v : O, u * v = 1
  split : ∀ x : F, x ≠ 0 → ∃ (n : ℤ) (u : O), x = pi ^ n * (u : F) ∧ red u ≠ 0

attribute [instance] Place.fld Place.chr

namespace Place

variable {F : Type} [Field F] (P : Place F)

/-- Order at least n, and the coefficient at n (which may be zero). -/
def At (x : F) (n : ℤ) (a : P.k) : Prop :=
  ∃ u : P.O, x = P.pi ^ n * (u : F) ∧ P.red u = a

theorem basic (u : P.O) : P.At (u : F) 0 (P.red u) := ⟨u, by simp, rfl⟩
theorem pi_at : P.At P.pi 1 1 := ⟨1, by simp, by simp⟩
theorem zero (n : ℤ) : P.At 0 n 0 := ⟨0, by simp, by simp⟩
theorem one : P.At 1 0 1 := ⟨1, by simp, by simp⟩
theorem nat (n : ℕ) : P.At (n : F) 0 (n : P.k) := ⟨n, by simp, by simp⟩
theorem int (n : ℤ) : P.At (n : F) 0 (n : P.k) := ⟨n, by simp, by simp⟩

theorem lead {x : F} (hx : x ≠ 0) :
    ∃ (n : ℤ) (a : P.k), P.At x n a ∧ a ≠ 0 := by
  obtain ⟨n,u,h,g⟩ := P.split x hx
  exact ⟨n, P.red u, ⟨u,h,rfl⟩,g⟩

namespace At
variable {P} {x y : F} {n m : ℤ} {a b : P.k}

theorem shift (h : P.At x n a) (hn : n = m) : P.At x m a := hn ▸ h

theorem change (h : P.At x n a) (ha : a = b) : P.At x n b := ha ▸ h

theorem unique (h : P.At x n a) (g : P.At x n b) : a = b := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  rw [hu] at hv
  exact congrArg P.red (Subtype.ext (mul_left_cancel₀ (zpow_ne_zero _ P.nz) hv))

theorem nonzero (h : P.At x n a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact ha (h.unique (P.zero _))

theorem neg (h : P.At x n a) : P.At (-x) n (-a) := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨-u, by simp, by simp⟩

theorem add (h : P.At x n a) (g : P.At y n b) : P.At (x+y) n (a+b) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := g
  exact ⟨u+v, by simp [mul_add], by simp⟩

theorem sub (h : P.At x n a) (g : P.At y n b) : P.At (x-y) n (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : P.At x n a) (g : P.At y m b) : P.At (x*y) (n+m) (a*b) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := g
  exact ⟨u*v, by rw [zpow_add₀ P.nz, Subring.coe_mul]; ring, by simp⟩

theorem smul (h : P.At x 0 a) (g : P.At y m b) : P.At (x*y) m (a*b) :=
  (h.mul g).shift (zero_add _)

theorem mul0 (h : P.At x n a) (g : P.At y 0 b) : P.At (x*y) n (a*b) :=
  (h.mul g).shift (add_zero _)

theorem pow (h : P.At x n a) (j : ℕ) : P.At (x^j) (n*j) (a^j) := by
  induction j with
  | zero => simpa using P.one
  | succ j ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul h

theorem inv (h : P.At x n a) (ha : a ≠ 0) : P.At (x⁻¹) (-n) (a⁻¹) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,hv⟩ := P.recip u ha
  have tuv : (u : F) * (v : F) = 1 := by exact_mod_cast hv
  have ruv : P.red u * P.red v = 1 := by rw [← map_mul,hv,map_one]
  refine ⟨v,?_, (eq_inv_of_mul_eq_one_right ruv)⟩
  rw [zpow_neg, mul_inv_rev, eq_inv_of_mul_eq_one_right tuv, mul_comm]

theorem div (h : P.At x n a) (g : P.At y m b) (hb : b ≠ 0) :
    P.At (x/y) (n-m) (a/b) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using h.mul (g.inv hb)

theorem downOne (h : P.At x n a) : P.At x (n-1) 0 := by
  obtain ⟨u,rfl,-⟩ := h
  refine ⟨P.p * u,?_, by simp [P.p_zero]⟩
  rw [Subring.coe_mul, P.coe_p, ← mul_assoc, ← zpow_add_one₀ P.nz, sub_add_cancel]

theorem up (h : P.At x n 0) : ∃ b, P.At x (n+1) b := by
  obtain ⟨u,rfl,h0⟩ := h
  obtain ⟨v,rfl⟩ := P.factor u h0
  exact ⟨P.red v,v, by rw [Subring.coe_mul, P.coe_p, zpow_add_one₀ P.nz, mul_assoc],rfl⟩

theorem down (h : P.At x n a) (hm : m < n) : P.At x m 0 := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, m = n-1-j := ⟨(n-1-m).toNat, by omega⟩
  rw [hj]
  clear hm hj
  induction j with
  | zero => simpa using h.downOne
  | succ j ih => convert ih.downOne using 1; omega

theorem le (h : P.At x n a) (g : P.At x m b) (hb : b ≠ 0) : n ≤ m := by
  by_contra! hmn
  exact hb (g.unique (h.down hmn))

theorem same (h : P.At x n a) (g : P.At x m b) (ha : a ≠ 0) (hb : b ≠ 0) :
    n = m := le_antisymm (h.le g hb) (g.le h ha)

theorem nonneg (h : P.At x n a) (hn : 0 ≤ n) : x ∈ P.O := by
  rcases hn.eq_or_lt with rfl|hlt
  · obtain ⟨u,hu,-⟩ := h
    simp [hu]
  · obtain ⟨u,hu,-⟩ := h.down hlt
    simp [hu]

end At

theorem coeff {x : F} (hx : x ∈ P.O) : P.At x 0 (P.red ⟨x,hx⟩) := P.basic ⟨x,hx⟩

theorem integral (x : F) : (∃ a, P.At x 0 a) ∨ ∃ n a, P.At x n a ∧ n < 0 ∧ a ≠ 0 := by
  by_cases hx : x = 0
  · exact .inl ⟨0,hx.symm ▸ P.zero 0⟩
  obtain ⟨n,a,h,ha⟩ := P.lead hx
  by_cases hn : n < 0
  · exact .inr ⟨n,a,h,hn,ha⟩
  exact .inl ⟨_, P.coeff (h.nonneg (le_of_not_gt hn))⟩

end Place
end Tilt
