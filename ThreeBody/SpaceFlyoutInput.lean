module

public import ThreeBody.SpaceFlyoutTriple
public import ThreeBody.SpatialBurrauPerturb

/-! # Exact initial data for the 36, 77, 85 triangle and its spatial neighbourhood -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton.Pythagoras
open Search Radix

variable {F : ℝ → Triple3} {D : Set ℝ} {Q V : Triple3}

open Family
open ThreeBody.Space.Burrau

/-- Centering is unnecessary. The first two masses are on the hypotenuse. -/
def initial : Triple3 :=
  (Seven.vector (-85/2) 0 0, Seven.vector (85/2) 0 0,
    Seven.vector (4633/170) (2772/85) 0)

lemma side_lengths :
    ‖initial.2.1-initial.1‖ = 85 ∧ ‖initial.2.2-initial.2.1‖ = 36 ∧
      ‖initial.2.2-initial.1‖ = 77 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm3]
    norm_num [initial,Seven.vector]

lemma input_values : realize firstBox.q = initial ∧ realize firstBox.v = 0 := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [realize,firstBox,Search.point,initial,Seven.vector]

def noise : ℝ := 1/2^152

lemma noise_bound : noise ≤ 1/65536 := by norm_num [noise]

structure Perturbed (Q V : Triple3) : Prop where
  position : Box9 noise Q initial
  velocity : Box9 noise V 0

lemma Perturbed.base : Perturbed initial 0 :=
  ⟨Box9.refl (by unfold noise; positivity) _,Box9.refl (by unfold noise; positivity) _⟩

lemma Perturbed.neg (h : Perturbed Q V) : Perturbed Q (-V) := by
  refine ⟨h.position,fun i => ?_⟩
  simpa using h.velocity i

lemma Perturbed.apart (h : Perturbed Q V) : Apart Q 35 := by
  have ha : Apart initial 36 := by
    obtain ⟨a,b,c⟩ := side_lengths
    unfold Apart
    rw [a,b,c]
    norm_num
  exact (ha.weaken (d := 35+2*(2*noise)) (by linarith only [noise_bound])).move h.position.norm

lemma Perturbed.ordinary (h : Perturbed Q V) : Sundman.ordinary Q :=
  h.apart.ordinary (by norm_num)

lemma Perturbed.at_start (h : Perturbed Q V) (H : MaximalFlight system Q V D F) :
    At firstBox D F := by
  have ht : (firstBox.time : ℝ) = 0 := Rat.cast_zero
  have hu : (uncertainty:ℝ) = 2*noise := by norm_num [uncertainty,noise]
  refine ⟨by rw [ht]; exact H.flight.origin,by rw [ht,H.position]; exact h.ordinary,?_⟩
  rw [Holds,ht,H.position,H.velocity.deriv,input_values.1,input_values.2]
  rw [show (firstBox.eq:ℝ) = 2*noise from hu,show (firstBox.ev:ℝ) = 2*noise from hu]
  exact ⟨h.position.norm,h.velocity.norm⟩

end Newton.Pythagoras

end ThreeBody.Space
