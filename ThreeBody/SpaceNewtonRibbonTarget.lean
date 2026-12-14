module

public import ThreeBody.SpaceNewtonRibbonMinimum

/-! # Polynomial predictions, exact clock alignment and midpoint error estimates -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}

/-- Both numerator polynomials use the panel coefficient scale. The two
tolerances are absolute errors in the original physical units. -/
structure Target where
  label : Pair
  time : Coeff
  dist : Coeff
  et : ℚ
  ed : ℚ

def Target.sync (b : Anchor) (g : Sheet) (p : Target) : Prop :=
  cost (minus (plus (times 2 b.clock) g.span) (times 2 p.time)) = 0

instance (b : Anchor) (g : Sheet) (p : Target) : Decidable (p.sync b g) := by
  unfold Target.sync; infer_instance

def sample (R : ℕ) (f : Table) (z : Coeff) : ℚ :=
  (cost (minus (middle f) (times (denom f) z)):ℚ)/((denom f:ℚ)*R)
def maxAbs (R : ℕ) (f : Table) : ℚ := (mass f:ℚ)/R

def Monitor.mid (b : Monitor) : ℚ :=
  b.pe + maxAbs b.size b.data * sample b.size (diff b.data) []

def Monitor.budget (b : Monitor) (p : Target) (h : ℚ) : ℚ :=
  2*b.mid*(p.et/h)/b.floor + (b.de + sample b.size b.data p.dist)

def Monitor.Hit (b : Monitor) (p : Target) (hl hu : ℚ) : Prop :=
  b.Up ∧ 0 < p.et ∧ p.et < hl/2 ∧ b.mid*hu < b.slope*p.et ∧
  b.budget p hl ≤ p.ed ∧ (cost p.dist:ℚ)/b.size + p.ed < 3/5

instance (b : Monitor) (p : Target) (hl hu : ℚ) : Decidable (b.Hit p hl hu) := by
  unfold Monitor.Hit; infer_instance

lemma val_zero (p : Coeff) (hx : |x| ≤ 1) (hp : cost p = 0) : ev p x = 0 := by
  have hh := eval_cost p hx
  rw [hp,Nat.cast_zero] at hh
  exact abs_nonpos_iff.mp hh

lemma Target.synced {p : Target} (hh : p.sync b₁ g) (R : ℕ) (hx : |x| ≤ 1) :
    timeValue R p.time x = b₁.time R x + timeValue R g.span x * (1/2) := by
  have he := val_zero _ hx hh
  rw [minus_ev,plus_ev,times_ev,times_ev] at he
  push_cast at he
  rw [Anchor.time,timeValue,timeValue,timeValue,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  linear_combination -(R:ℝ)⁻¹/2 * he

lemma atScale_abs (f : Table) (R : ℕ) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    |atScale R f x t| ≤ (maxAbs R f:ℝ) := by
  rw [atScale,abs_div,abs_of_nonneg (show 0 ≤ (R:ℝ) by positivity),maxAbs]
  push_cast
  exact div_le_div_of_nonneg_right (val_cost _ hx ht) (by positivity)

lemma sample_ok (f : Table) (z : Coeff) (R : ℕ) (hx : |x| ≤ 1) :
    |atScale R f x (1/2) - timeValue R z x| ≤ sample R f z := by
  have hd : 0 < ((denom f):ℝ) := by rw [denom_eq]; positivity
  have he := eval_cost (minus (middle f) (times (denom f) z)) hx
  rw [minus_ev,times_ev,Int.cast_natCast,val_middle,←mul_sub,abs_mul,abs_of_pos hd] at he
  rw [atScale,timeValue,←sub_div,abs_div,abs_of_nonneg (show 0 ≤ (R:ℝ) by positivity),sample]
  push_cast
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hd).mpr (by rw [mul_comm]; exact he)) (by positivity)

lemma sample_zero (f : Table) (R : ℕ) (hx : |x| ≤ 1) :
    |atScale R f x (1/2)| ≤ sample R f [] := by
  simpa only [timeValue,ev,zero_div,sub_zero] using sample_ok f [] R hx

lemma midpoint : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num

namespace Monitor.Resolved
variable {b : Monitor} (hb : b.Resolved M F i₀ s h x)
include hb

theorem mid : |ray F i₀ s h (1/2)| ≤ b.mid := by
  have he := hb.1.radial (1/2) midpoint
  have hm := atScale_abs b.data b.size hb.1.parameter (in_unit midpoint)
  have hv := sample_zero (diff b.data) b.size hb.1.parameter
  rw [Monitor.mid,Rat.cast_add,Rat.cast_mul]
  have hh := mul_le_mul hm hv (abs_nonneg _) ((abs_nonneg _).trans hm)
  rw [←abs_mul] at hh
  have hz := (abs_add_le _ _).trans (add_le_add he hh)
  rwa [sub_add_cancel] at hz

theorem range (p : Target) :
    |‖approach F i₀ s h (1/2)‖ - timeValue b.size p.dist x| ≤
      ((b.de + sample b.size b.data p.dist:ℚ):ℝ) := by
  rw [Rat.cast_add]
  exact (abs_sub_le _ _ _).trans (add_le_add (hb.1.dist _ midpoint)
    (sample_ok _ _ _ hb.1.parameter))

end Monitor.Resolved

end Ribbon

end Newton

end ThreeBody.Space
