module

public import ThreeBody.SpatialEscapeExactData

/-! # Both inequalities are equalities and every strict test fails at launch -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)


namespace LimitCase
open Ejection.Line (pt Inline)

lemma start (H : MaximalFlight system positions velocities D f) :
    rho system f 0 = 7/4 ∧ radialSpeed system f 0 = 1 ∧ innerRadius (f 0) = 1 := by
  have hd : deriv (jacobi system f) 0 = Flyout.offset system velocities :=
    (Flyout.offset_deriv system H.velocity).deriv
  rw [rho,radialSpeed,hd,jacobi,H.position]
  exact ⟨radius,speed,sizes.1⟩

theorem tight (H : MaximalFlight system positions velocities D f) :
    Border system (system.energyOf positions velocities) (14/11) f 0 ∧
      score system (14/11) f 0 = 0 ∧
      system.energyOf positions velocities + pairProduct system / (14/11) = 0 := by
  obtain ⟨ha,hb,hc⟩ := start H
  have hs : score system (14/11) f 0 = 0 := by rw [score,ha,hb,payment]
  have he : system.energyOf positions velocities + pairProduct system / (14/11) = 0 := by
    rw [energy,sizes.2.2.2]
    norm_num
  exact ⟨⟨by rw [hc]; norm_num,by rw [ha,sizes.2.1]; norm_num,by rw [hb];norm_num,
    hs.ge,by rw [he,hs,mul_zero,zero_div]⟩,hs,he⟩

/-- At the exact launch the strict test fails at every length. -/
theorem excluded (H : MaximalFlight system positions velocities D f)
    (L : ℝ) : ¬ Certificate system (system.energyOf positions velocities) L f 0 := by
  intro hi
  have hg := hi.best (H.flight.laws _ H.flight.origin)
  rw [Optimized,(start H).1,cutoff] at hg
  exact (Test.fast hg).ne ((tight H).2.1.symm)

lemma windows (H : MaximalFlight system positions velocities D f)
    (g₀ : Gain system D f 0 (14/11) v) (hs : 1/v ≤ s) :
    ∃ u ∈ Ioo s (s+8), (f u).2.1 = (f u).2.2 := by
  have hu := (div_pos one_pos g₀.speed).le.trans hs
  have hv := (div_le_iff₀ g₀.speed).mp hs
  obtain ⟨hq,hw⟩ := aligned
  refine Ejection.Line.hit H hq hw (by linarith) (g₀.full hu)
    (g₀.full (show 0 ≤ s+8 by linarith)) (d:=2) (B:=14/11) (k:=1/6)
    (by norm_num) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    have hd := g₀.apart t (hu.trans ht.1)
    rw [(start H).1,sizes.2.1,sub_zero] at hd
    linarith only [hv,hd,mul_le_mul_of_nonneg_left ht.1 g₀.speed.le]
  · exact fun t ht => (g₀.pair t (hu.trans ht.1)).le
  norm_num [gm,Detection.attraction,system]

theorem release :
    ∃ D f, MaximalFlight system positions velocities D f ∧
      BoundedPair.Outcome D f ∧
      (∀ L, ¬ Certificate system (system.energyOf positions velocities) L f 0) ∧
      ∃ v, Gain system D f 0 (14/11) v ∧
        ∀ s ≥ 1/v, ∃ u ∈ Ioo s (s+8), (f u).2.1 = (f u).2.2 := by
  obtain ⟨D,f,H⟩ := spatial system positions velocities ordinary
  have hi := (tight H).1
  obtain ⟨v,hv⟩ := hi.gain (Ejection.journey H) H.flight.origin
  exact ⟨D,f,H,hi.outcome (Ejection.journey H) H.flight.origin,excluded H,
    v,hv,fun _ hs => windows H hv hs⟩

end LimitCase

end Tidal.Endpoint

end ThreeBody.Space
