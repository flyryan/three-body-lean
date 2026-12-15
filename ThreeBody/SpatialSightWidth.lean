module

public import ThreeBody.SpatialSightExtrema

/-! # Exact width of the velocity projection for a periodic binary -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Sight
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}

open ThreeBody.Space.Tidal.Passage (Comparison Side distance vector rate)
open Beyond (ratio)
variable {X Y : ℝ → E} {p q : E}
def center (M : Masses) (p x y : E) :=
  gm M * ⟪moment p (moment x y),RadialPhase.vector (gm M) x y⟫

lemma signs {z : ℝ} (ha : (a-z)^2 = c^2) (hb : (b-z)^2 = c^2)
    (hab : a < b) (hc : 0 < c) : b-a = 2*c := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ha with h|h <;>
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hb with u|u <;> linarith

variable (g : Comparison M f X Y W T)
include g

lemma endpoint (he : IsLocalExtr (fun s => ⟪p,Y s⟫) t) :
    (⟪p,Y t⟫ * ‖moment (X 0) (Y 0)‖^2 - center M p (X 0) (Y 0))^2 =
      (gm M * ‖moment p (moment (X 0) (Y 0))‖)^2 := by
  have hx := stationary g he
  have hr := g.law.clear t
  rw [center,←Passage.same_moment g t,←Passage.same_eccentricity g t,velocity,
    add_sub_cancel_left,mul_pow,extreme hx,mul_pow,div_pow]
  field_simp

theorem width (hp : moment p (moment (X 0) (Y 0)) ≠ 0) :
    ∃ s t, ⟪p,Y s⟫ < ⟪p,Y t⟫ ∧ (∀ u, ⟪p,Y u⟫ ∈ Icc ⟪p,Y s⟫ ⟪p,Y t⟫) ∧
      (⟪p,Y t⟫-⟪p,Y s⟫)*‖moment (X 0) (Y 0)‖^2 =
        2*(gm M * ‖moment p (moment (X 0) (Y 0))‖) := by
  have hr : Function.Periodic (fun t => ⟪p,Y t⟫) T := fun t => by
    dsimp only
    rw [(g.law.cycle t).2]
  have hc := continuous_iff_continuousAt.mpr fun t => (curvature g p t).continuousAt
  have hi := hr.compact_of_continuous g.law.duration.ne' hc
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := hi.exists_isMinOn (range_nonempty _) continuousOn_id
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hi.exists_isMaxOn (range_nonempty _) continuousOn_id
  have hst (u : ℝ) : ⟪p,Y u⟫ ∈ Icc ⟪p,Y s⟫ ⟪p,Y t⟫ :=
    ⟨hs (mem_range_self u),ht (mem_range_self u)⟩
  have hn : ⟪p,Y s⟫ < ⟪p,Y t⟫ := by
    by_contra! h
    exact hp (constant_projection g (c:=⟪p,Y s⟫)
      fun u => le_antisymm ((hst u).2.trans h) (hst u).1)
  have hj : 0 < ‖moment (X 0) (Y 0)‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [he] at hp
    exact hp (by ext i;fin_cases i <;> simp [moment])
  refine ⟨s,t,hn,hst,?_⟩
  rw [sub_mul]
  exact signs (endpoint g (.inl (Eventually.of_forall fun u => (hst u).1)))
    (endpoint g (.inr (Eventually.of_forall fun u => (hst u).2)))
    (mul_lt_mul_of_pos_right hn (sq_pos_of_pos hj))
    (mul_pos (gm_pos M) (norm_pos_iff.mpr hp))

end Tidal.Sight

end ThreeBody.Space
