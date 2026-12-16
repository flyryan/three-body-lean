module

public import ThreeBody.SpatialAliasCoincide

/-! # How a simultaneous binary collision fixes the spectator in every orbit comparison -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)
open Axial
open Ejection.Line (pt)
namespace Ambiguous
variable {q v l m z i u' : ℝ}

lemma preserve (hs : Scale s N M) : ratioOf M=ratioOf N := by
  rw [ratioOf,ratioOf,hs.one,hs.two,hs.three]
  have := hs.pos
  have := N.h₁
  field_simp

lemma aligned (k : Naming) (hj : P.2.1=P.2.2) (ha : P.1 ≠ P.2.1)
    (hi : (k.apply P).2.1=(k.apply P).2.2) (M : Masses) :
    ratioOf (k.body M)=ratioOf M := by
  cases k with
  | abc => rfl
  | bca => exact (ha (hi.symm.trans hj.symm)).elim
  | cab => exact (ha hi).elim
  | bac => exact (ha (hi.trans hj.symm)).elim
  | cba => exact (ha hi.symm).elim
  | acb =>
    change (M.m₃+M.m₂)/M.m₁=(M.m₂+M.m₃)/M.m₁
    rw [add_comm]

lemma same_ratio (j : Sight M e D f t d) (k : Sight N h F g t w)
    (ho : SameOrbit M N P V Q W D F f g) : ratioOf M=ratioOf N := by
  obtain ⟨s,L,r,hs,hb,_,O,x,y,_,_,hl⟩ := ho
  have hi : (r.apply (s • g t)).2.1=(r.apply (s • g t)).2.2 := by
    dsimp only at hl
    rw [←hl t j.here]
    change O (f t).2.1 + _=O (f t).2.2 + _
    rw [j.same]
    rfl
  have hj : (s • g t).2.1=(s • g t).2.2 := by
    change s • (g t).2.1=s • (g t).2.2
    rw [k.same]
  have ha : (s • g t).1 ≠ (s • g t).2.1 := by
    intro he
    have ha : (g t).1=(g t).2.1 := smul_right_injective E hs.pos.ne' he
    have hz := k.radius_pos
    simp [jacobi,Flyout.offset,Burrau.pair,ha,k.same] at hz
  rw [←hb,aligned r hj ha hi L,preserve hs]

lemma Pair.different (data : Pair M N l) : ratioOf N < ratioOf M := by
  have hp := mul_pos (show 0 < l by linarith only [data.incline])
    (show 0 < 1+ratioOf N by linarith only [ratio_pos N])
  linarith only [hp,data.change]

lemma Pair.distinct (data : Pair M N l) (j : Sight M e D f t d)
    (k : Sight N h F g t w) : ¬SameOrbit M N P V Q W D F f g :=
  fun ho => data.different.ne' (same_ratio j k ho)

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
