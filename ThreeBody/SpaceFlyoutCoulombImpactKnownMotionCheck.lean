module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownMotion

/-! # Outward exclusion at degree nineteen -/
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

namespace Narrow.Moving

def obstruct (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ x y : Band) : Bool :=
  let U := a₁*x*x+a₂*x*y+a₃*y*y
  let V := b₀*x+b₁*y
  let W := (b₂*x*x+b₃*y*y)*x
  (U*a₀).above || (U*V-W*a₀).misses

lemma valid {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ x y : ℝ} {u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ X Y : Band}
    (ha₀ : u₀.contains a₀) (ha₁ : u₁.contains a₁) (ha₂ : u₂.contains a₂) (ha₃ : u₃.contains a₃)
    (hb₀ : v₀.contains b₀) (hb₁ : v₁.contains b₁) (hb₂ : v₂.contains b₂) (hb₃ : v₃.contains b₃)
    (hx : X.contains x) (hy : Y.contains y)
    (hr : Relation a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ x y) : obstruct u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ X Y=false := by
  have hu := Band.add (Band.add (Band.mul (Band.mul ha₁ hx) hx)
    (Band.mul (Band.mul ha₂ hx) hy)) (Band.mul (Band.mul ha₃ hy) hy)
  have hv := Band.add (Band.mul hb₀ hx) (Band.mul hb₁ hy)
  have hw := Band.mul (Band.add (Band.mul (Band.mul hb₂ hx) hx) (Band.mul (Band.mul hb₃ hy) hy)) hx
  unfold obstruct
  exact Bool.or_eq_false_iff.mpr ⟨Band.not_above (Band.mul hu ha₀) hr.1,
    Band.not_miss (Band.sub (Band.mul hu hv) (Band.mul hw ha₀)) hr.2⟩

def test (a T D : Band) : Bool :=
  let den := 63+(375-525*D)*T
  let b := ((525*D-125)*a-225*D+75)/den
  let g := 1-36*(a+T*b)+10*T*(15*a+5*(T*b)-3)
  den.above && (g.below || (278784*a*T*(4*D-3*T)^3-25*(b*g)^2).misses ||
    (bP4 a b T*bP7 a b T D-bP5 a b T*bP6 a b T D).misses || (bP3 a b T D).below ||
    obstruct (bP8 a b T D) (bP9 a b T) (bP10 a b T) (bP11 a b T)
      (bP12 a b T D) (bP13 a b T D) (bP14 b) (bP15 b) (bP7 a b T D) (-bP6 a b T D))

lemma survives {a b T D : ℝ} (j₀ : ExistsAt a b T D) :
    Band.Survives test a T D := by
  intro a₀ T₀ D₀ ha hT hD
  let den := 63+(375-525*D₀)*T₀
  let b₀ := ((525*D₀-125)*a₀-225*D₀+75)/den
  let g := 1-36*(a+T*b)+10*T*(15*a+5*(T*b)-3)
  let g₀ := 1-36*(a₀+T₀*b₀)+10*T₀*(15*a₀+5*(T₀*b₀)-3)
  unfold test
  apply Band.not_both
  intro h₁
  have hlo : 0<den.lo := of_decide_eq_true h₁
  have hb : b₀.contains b := by
    rw [j₀.scale]
    exact (Band.div (Band.add (Band.sub (Band.mul (Band.sub (Band.mul (Band.num 525) hD) (Band.num 125))
      ha) (Band.mul (Band.num 225) hD)) (Band.num 75)) (Band.add (Band.num 63) (Band.mul (Band.sub
      (Band.num 375) (Band.mul (Band.num 525) hD)) hT)) hlo)
  have hg : g₀.contains g := by
    exact (Band.add (Band.sub Band.one (Band.mul (Band.num 36) (Band.add ha (Band.mul hT hb)))) (Band.mul
      (Band.mul (Band.num 10) hT) (Band.sub (Band.add (Band.mul (Band.num 15) ha) (Band.mul (Band.num
      5) (Band.mul hT hb))) (Band.num 3))))
  have hm : (278784*a₀*T₀*(4*D₀-3*T₀)^3-25*(b₀*g₀)^2).contains
      (278784*a*T*(4*D-3*T)^3-25*(b*g)^2) := by
    exact (Band.sub (Band.mul (Band.mul (Band.mul (Band.num 278784) ha) hT) (Band.pow (Band.sub (Band.mul
      (Band.num 4) hD) (Band.mul (Band.num 3) hT)) 3)) (Band.mul (Band.num 25) (Band.pow (Band.mul hb
      hg) 2)))
  have hdet := Band.sub (Band.mul (nearP4 ha hb hT) (nearP7 ha hb hT hD))
    (Band.mul (nearP5 ha hb hT) (nearP6 ha hb hT hD))
  simp only [Bool.or_eq_false_iff]
  exact ⟨⟨⟨⟨Band.not_below hg j₀.pressure,Band.not_miss hm j₀.mass⟩,Band.not_miss hdet j₀.det⟩,
    Band.not_below (nearP3 ha hb hT hD) j₀.speed⟩,
    valid (nearP8 ha hb hT hD) (nearP9 ha hb hT) (nearP10 ha hb hT) (nearP11 ha hb hT)
      (nearP12 ha hb hT hD) (nearP13 ha hb hT hD) (nearP14 hb) (nearP15 hb)
      (nearP7 ha hb hT hD) (Band.negative (nearP6 ha hb hT hD)) j₀.rule⟩

end Narrow.Moving

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
