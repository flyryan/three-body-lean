module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownDyadic

/-! # Certified outward products and positive division -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Resolution

namespace Band

variable {x₀ y₀ : Band} {d₀ d₁ : ℝ}

/-- Outward rounding for signed integer quotients. -/
theorem floor_bound (a : ℤ) {b : ℤ} (hb : 0<b) : ((a/b:ℤ):ℝ)*b ≤ a := by
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem ceil_bound (a : ℤ) {b : ℤ} (hb : 0<b) : (a:ℝ) ≤ ((-(-a/b):ℤ):ℝ)*b := by
  have h := floor_bound (-a) hb
  rw [Int.cast_neg] at h ⊢
  rw [neg_mul]
  exact le_neg.mpr h

lemma along {a b c l r d : ℝ} (ha : a ≤ d) (hb : d ≤ b)
    (h₀ : l ≤ a*c ∧ a*c ≤ r) (h₁ : l ≤ b*c ∧ b*c ≤ r) :
    l ≤ d*c ∧ d*c ≤ r := by
  rcases le_total 0 c with h|h
  · exact ⟨h₀.1.trans (mul_le_mul_of_nonneg_right ha h),
      (mul_le_mul_of_nonneg_right hb h).trans h₁.2⟩
  exact ⟨h₁.1.trans (mul_le_mul_of_nonpos_right hb h),
    (mul_le_mul_of_nonpos_right ha h).trans h₀.2⟩

lemma corners {a b c d e₀ e₁ : ℝ} (ha : a ≤ e₀) (hb : e₀ ≤ b)
    (hc : c ≤ e₁) (hd : e₁ ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ e₀*e₁ ∧
    e₀*e₁ ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  apply along ha hb
  · rw [mul_comm a e₁]
    apply along hc hd <;> simp only [mul_comm c a,mul_comm d a,min_le_iff,le_max_iff] <;> simp
  rw [mul_comm b e₁]
  apply along hc hd <;> simp only [mul_comm c b,mul_comm d b,min_le_iff,le_max_iff] <;> simp

theorem mul (h₀ : x₀.contains d₀) (h₁ : y₀.contains d₁) :
    (x₀*y₀).contains (d₀*d₁) := by
  have h := corners h₀.1 h₀.2 h₁.1 h₁.2
  have hu : 0 < unit := by norm_num [unit]
  change (times x₀ y₀).contains _
  simp only [contains,times]
  constructor
  · apply le_of_mul_le_mul_right _ unit_pos
    refine (floor_bound _ hu).trans ?_
    rw [show d₀*d₁*(unit:ℝ)*unit = d₀*unit*(d₁*unit) by ring]
    simpa only [Int.cast_mul,Int.cast_min] using h.1
  apply le_of_mul_le_mul_right _ unit_pos
  refine le_trans ?_ (ceil_bound _ hu)
  rw [show d₀*d₁*(unit:ℝ)*unit = d₀*unit*(d₁*unit) by ring]
  simpa only [Int.cast_mul,Int.cast_max] using h.2

theorem inverse (h₁ : y₀.contains d₁) (hlo : 0<y₀.lo) :
    y₀.invPos.contains d₁⁻¹ := by
  have h₀ : (0:ℝ) < y₀.lo := by exact_mod_cast hlo
  have hd := h₀.trans_le h₁.1
  have hv := pos_of_mul_pos_left hd unit_pos.le
  have hy : (0:ℝ) < y₀.hi := hd.trans_le h₁.2
  have hhi : 0<y₀.hi := by exact_mod_cast hy
  simp only [contains,invPos,inv_mul_eq_div]
  constructor
  · apply (le_div_iff₀ hv).2
    apply le_of_mul_le_mul_right _ unit_pos
    rw [mul_assoc]
    have hn : (0:ℝ) ≤ ((unit^2/y₀.hi:ℤ):ℝ) := by
      exact_mod_cast Int.ediv_nonneg (sq_nonneg unit) hhi.le
    refine (mul_le_mul_of_nonneg_left h₁.2 hn).trans ?_
    rw [← pow_two, ← Int.cast_pow]
    exact floor_bound _ hhi
  apply (div_le_iff₀ hv).2
  apply le_of_mul_le_mul_right _ unit_pos
  rw [mul_assoc]
  have hc := ceil_bound (unit^2) hlo
  rw [Int.cast_pow,pow_two] at hc
  have hn := nonneg_of_mul_nonneg_left ((mul_nonneg unit_pos.le unit_pos.le).trans hc) h₀
  exact hc.trans (mul_le_mul_of_nonneg_left h₁.1 hn)

theorem div (h₀ : x₀.contains d₀) (h₁ : y₀.contains d₁) (hlo : 0<y₀.lo) :
    (x₀/y₀).contains (d₀/d₁) := by
  rw [div_eq_mul_inv]
  exact mul h₀ (inverse h₁ hlo)

def power (x₀ : Band) : ℕ → Band
  | 0 => 1
  | 1 => x₀
  | n+2 => power x₀ (n+1)*x₀

instance : Pow Band ℕ := ⟨power⟩

theorem pow (h₀ : x₀.contains d₀) (n : ℕ) : (x₀^n).contains (d₀^n) := by
  change (power x₀ n).contains _
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih =>
    cases n with
    | zero => rw [pow_one]; exact h₀
    | succ n => rw [pow_succ]; exact mul ih h₀

end Band

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
