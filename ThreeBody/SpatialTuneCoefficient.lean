module

public import ThreeBody.SpatialTunePeriod

/-! # The exact accumulation constant in terms of the pass number -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Curve
variable {φ : ℝ → ℝ} (H : Curve φ) {n m : ℕ}
include H

def finalSpin (n : ℕ) := target (φ (H.contact n)) (H.contact n)

lemma limiting_period (F : Sweep (φ H.tuned) H.tuned) {L : ℝ}
    (hr : Average.Realization (φ H.tuned) H.tuned e F.D F.f L) :
    ∃ P : ℝ, 0 < P ∧ Tendsto (fun n => F.date n / ((n:ℝ)+1)) atTop (𝓝 P) ∧
      Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * H.finalSpin n) atTop (𝓝 (2*√L/P^2)) := by
  obtain ⟨l,θ,W,d,m,_⟩ := hr.formula
  obtain ⟨phase,T,C,g⟩ := m.phases
  have hl := m.root
  have hp : 0 < 2*π/(l^3/2) := by positivity
  refine ⟨_,hp,F.period g,?_⟩
  refine ((H.asymptotic F hr).div ((F.period g).pow 2) (by positivity)).congr'
    (Eventually.of_forall fun n => ?_)
  have ht := F.date_pos n
  have hm : 0 < (n:ℝ)+1 := by positivity
  change F.date n ^ 2 * H.finalSpin n / (F.date n / ((n:ℝ)+1))^2 = _
  field_simp

theorem coefficient :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * H.finalSpin n) atTop (𝓝 c) := by
  obtain ⟨F⟩ := H.pull H.result.1
  obtain ⟨L,hr⟩ := Average.realize (H.chosen F)
  obtain ⟨P,hp,_,hc⟩ := H.limiting_period F hr
  have hl := hr.positive
  exact ⟨_,by positivity,hc⟩

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
