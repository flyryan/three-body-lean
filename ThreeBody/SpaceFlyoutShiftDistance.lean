module

public import ThreeBody.SpaceFlyoutShiftRadicals

/-! # Recover both launch velocities for a prescribed positive limiting distance -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Wave.Sparse Wave.Numerical Enclosures
namespace Probe
variable {n N i : ℕ} {lo hi q : ℚ} {ia ib ix : Ball} {z₀ : Wave.Numerical.Request}
  {F : Wave.Numerical.Formula} {w₀ : Query}

open Depth Depth.Demand

/-- The two answers may have overlapping numerical enclosures at low
precision. They represent distinct real launches at every positive distance. -/
theorem distance (h : prepare w₀ n N = some F)
    (h₁ : hi ≤ Shift.maximum) (hl : (lo:ℝ) ≤ r) (hu : r ≤ (hi:ℝ)) (hr : 0 < r) (i : ℕ) :
    ∃ (g : Curve (schedule w₀)) (a b : ℝ), Branches g r a b ∧
      asks w₀ (schedule w₀ a) a ∧ asks w₀ (schedule w₀ b) b ∧
      (paired F w₀ n i lo hi).1.contains a ∧ (paired F w₀ n i lo hi).2.contains b := by
  obtain ⟨hw,hn,hv⟩ := ready h
  let g := Depth.Demand.curve hw
  have hm := hu.trans (show (hi:ℝ) ≤ (Shift.maximum:ℝ) by exact_mod_cast h₁)
  obtain ⟨a,b,hb⟩ := branches g hr (hm.trans (by norm_num [Shift.maximum,Depth.cap]))
  refine ⟨g,a,b,hb,respects hw hb.left.1,respects hw hb.right.1,?_⟩
  obtain ⟨A,hA⟩ := hb.attained.1
  obtain ⟨B,hB⟩ := hb.attained.2
  have za := g.limit.larger g.result.1 hb.left.1 hb.left.2
  have zb := g.limit.larger hb.right.1 g.result.1 hb.right.2
  exact ⟨(branches_ok hw hn hv h₁ hl hu A hA i).1 (za.trans_eq g.result.2),
    (branches_ok hw hn hv h₁ hl hu B hB i).2 (g.result.2.symm.trans_lt zb)⟩

/-- Require strict separation of the returned rational intervals. -/
def disjoint (F : Wave.Numerical.Formula) (w : Query) (n i : ℕ) (lo hi : ℚ) :
    Option (Wave.Numerical.Result × Wave.Numerical.Result) :=
  let v := paired F w n i lo hi
  if 0 < lo ∧ lo ≤ hi ∧ hi ≤ 1/160000000000 ∧ v.1.hi < v.2.lo then some v else none

theorem disjoint_ok {u v : Wave.Numerical.Result} (h : prepare w₀ n N = some F)
    (hs : disjoint F w₀ n i lo hi = some (u,v)) :
    0 < lo ∧ lo ≤ hi ∧ hi ≤ Shift.maximum ∧ u.hi < v.lo ∧
      ∃ g : Curve (schedule w₀), ∀ r ∈ Icc (lo:ℝ) (hi:ℝ),
      ∃ a b, Branches g r a b ∧ asks w₀ (schedule w₀ a) a ∧ asks w₀ (schedule w₀ b) b ∧
        u.contains a ∧ v.contains b := by
  let z := paired F w₀ n i lo hi
  have he : 0 < lo ∧ lo ≤ hi ∧ hi ≤ 1/160000000000 ∧ z.1.hi < z.2.lo ∧ z = (u,v) := by
    simp only [disjoint] at hs
    split at hs
    next h₀ => exact ⟨h₀.1,h₀.2.1,h₀.2.2.1,h₀.2.2.2,Option.some.inj hs⟩
    contradiction
  obtain ⟨ha,hb,hc,hd,he⟩ := he
  have hx : z.1 = u := congrArg Prod.fst he
  have hy : z.2 = v := congrArg Prod.snd he
  subst u v
  refine ⟨ha,hb,hc,hd,Depth.Demand.curve (ready h).1,?_⟩
  intro r hr
  obtain ⟨_,ht⟩ := distance h hc hr.1 hr.2 (lt_of_lt_of_le (by exact_mod_cast ha) hr.1) i
  exact ht

end Probe

end Tidal.Shooting.Shift

end ThreeBody.Space
