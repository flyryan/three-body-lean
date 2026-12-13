module

public import ThreeBody.SpaceNewtonSwiftCap
public import ThreeBody.SpaceNewtonTwelve

/-! # A sufficient integer test for the original physical panel validator. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
namespace Swift
variable {p q : Coeff} {a b c : ℤ} {i j : ℕ}

variable {L : Law} {g : Panel} {l : Lines} {w₀ : Vec} {B₀ B₁ : Box} {gs : List Panel}

def total (R : ℕ) (l : Lines) (w : Vec) : ℕ :=
  let u := directed l
  max (cap R (squareZ u.1) w.1)
    (max (cap R (squareZ u.2.1) w.2.1) (cap R (squareZ u.2.2) w.2.2))

lemma total_le (R : ℕ) (l : Lines) (w : Vec) : totalCost R l w ≤ total R l w :=
  max_le_max (cost_le_cap _ _ _) (max_le_max (cost_le_cap _ _ _) (cost_le_cap _ _ _))

/-- Uses the same acceleration residual and initial errors as the original
checker, replacing only the largest pole convolutions by a majorant. -/
@[noinline] def charge (g : Panel) (L : Law) : ℚ :=
  let j := clear (L.timeScale g.span)
  let bound := (total g.scale g.pos g.poles:ℚ) / ((g.scale:ℚ)^8 * g.gap^2)
  (g.span^2 * (L.total * bound) +
    linearBound j g.scale (model g.pos g.poles) (differentiate (differentiate g.pos))) +
    g.span^2 * (4 * L.total / g.gap^3) * g.dq

lemma charge_le (g : Panel) (hl : 0 ≤ L.total) : g.charge L ≤ charge g L := by
  unfold Panel.charge discrepancy charge
  dsimp only
  refine add_le_add_left (add_le_add_left ?_ _) _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by exact_mod_cast total_le _ _ _) (by positivity)) hl)
    (sq_nonneg _)

def check (L : Law) (b : Box) (g : Panel) : Bool :=
  decide (0 ≤ L.total ∧ 0 < g.scale ∧ g.span ≠ 0 ∧ 0 < g.gap ∧ 0 ≤ g.dq ∧ 0 ≤ g.dv ∧
    pairChecks g.scale (g.gap+2*g.dq) g.pos g.poles = true ∧
    g.qStart b + |g.span| * g.dv < g.dq ∧ g.vStart b + charge g L ≤ |g.span| * g.dv)

theorem check_ok (hc : check L B₀ g = true) : Newton.check L B₀ g = true := by
  obtain ⟨hl,hs,hh,hg,hq,hv,hp,ha,hb⟩ := of_decide_eq_true hc
  exact decide_eq_true ⟨hs,hh,hg,hq,hv,hp,ha,
    (add_le_add_right (charge_le _ hl) _).trans hb⟩

def walk (L : Law) : Box → List Panel → Option Box
  | b, [] => some b
  | b, g::gs => if check L b g then walk L (g.after b) gs else none

theorem walk_ok (hc : walk L B₀ gs = some B₁) : Newton.walk L B₀ gs = some B₁ := by
  induction gs generalizing B₀ with
  | nil => exact hc
  | cons g gs ih =>
    rw [walk] at hc
    split at hc
    next he =>
      rw [Newton.walk,ite_eq_left (check_ok he)]
      exact ih hc
    contradiction

end Swift

end Newton

end ThreeBody.Space
