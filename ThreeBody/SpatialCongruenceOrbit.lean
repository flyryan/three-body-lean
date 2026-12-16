module

public import ThreeBody.SpatialCongruenceRigid
public import ThreeBody.SpatialCongruenceTwo

/-! # When the distance graphs determine the entire motion -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}


/-- One change of inertial frame carries both the initial data and the entire
maximal motion, including values at every binary collision. -/
def Together (P V Q W : Triple3) (D F : Set ℝ) (f g : ℝ → Triple3) :=
  D = F ∧ ∃ (R : E ≃ₗᵢ[ℝ] E) (x y : E),
    shiftBy x (send R.toLinearIsometry P) = Q ∧
    shiftBy y (send R.toLinearIsometry V) = W ∧
    ∀ t ∈ D, shiftBy (x + t • y) (send R.toLinearIsometry (f t)) = g t

lemma together_iff (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Together P V Q W D F f g ↔ Equivalent P V Q W := by
  constructor
  · rintro ⟨_,R,x,y,hx,hy,_⟩
    exact ⟨R,x,y,hx,hy⟩
  intro he
  obtain ⟨hr,hd⟩ := criterion.mp he
  have hh := (inputs H K ho hp).mp ⟨hr,Or.inl hd⟩
  obtain ⟨R,x,y,hx,hy⟩ := he
  have hf := flight x y (Tidal.Ejection.Frame.flight R.toLinearIsometry H.flight)
  have hv := moved_deriv x y (Tidal.Ejection.Frame.three_rate R.toLinearIsometry H.velocity)
  rw [hy] at hv
  have heq := (K.longest _ _ _ hf (by simp only [move,H.position,zero_smul,add_zero,hx]) hv).2
  exact ⟨hh.1,R,x,y,hx,hy,fun _ ht => (heq ht).symm⟩

lemma observations_iff (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 2 f g ↔ rows P V = rows Q W := by
  have hf := dynamics H ho
  have hg := dynamics K hp
  rw [←show Three 2 (observed f) (observed g) ↔ Observations 2 f g from
    ⟨observe hf,convert_obs hf hg⟩,second hf hg,rows_iff,triple_inputs H,triple_inputs K]

/-- For a record that ever ceases to be equilateral there is no ambiguity
in the entire motion apart from a single change of frame. -/
theorem classify (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    History D F f g ↔ Together P V Q W D F f g ∨
      (Observations 2 f g ∧ ∀ t ∈ D, Equilateral (f t)) := by
  rw [←inputs H K ho hp,together_iff H K ho hp,criterion,
    observations_iff H K ho hp,←uniform_iff H ho,Sides.Match,and_or_left]

theorem fifth (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
    (hne : ∃ t ∈ D, ¬Equilateral (f t)) :
    Observations 5 f g ↔ Together P V Q W D F f g := by
  rw [five H K ho hp,classify H K ho hp]
  obtain ⟨s,hs,hn⟩ := hne
  exact or_iff_left (fun h => hn (h.2 s hs))

/-- Two derivatives already leave at most two distinct spatial motions,
modulo a single change of inertial frame on each motion. -/
theorem at_most_two {S Z : Triple3} {L : Set ℝ} {k : ℝ → Triple3}
    (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (J : MaximalFlight M S Z L k)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) (hj : Sundman.ordinary S)
    (h : Observations 2 f g) (u : Observations 2 g k) :
    Together P V Q W D F f g ∨ Together Q W S Z F L g k ∨ Together P V S Z D L f k := by
  rw [together_iff H K ho hp,together_iff K J hp hj,together_iff H J ho hj,
      criterion,criterion,criterion]
  have hr := (observations_iff H K ho hp).mp h
  have hs := (observations_iff K J hp hj).mp u
  rcases two hr hs with ha|ha|ha
  · exact Or.inl ⟨hr,ha⟩
  · exact Or.inr (Or.inl ⟨hs,ha⟩)
  exact Or.inr (Or.inr ⟨hr.trans hs,ha⟩)

end ThreeBody.Space.Congruence
