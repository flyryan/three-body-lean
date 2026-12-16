module

public import ThreeBody.SpaceFlyoutCoulombImpactSixteen
public import ThreeBody.SpatialAliasEnclosure

/-! # Motion with a given mass list and gravitational constant -/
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

/-- One label assignment preserving every mass. An isometry and a common
position and velocity shift must agree simultaneously at launch. -/
def FixedStart (M : Masses) (P V Q W : Triple3) : Prop :=
  ∃ k : Naming, k.body M=M ∧ Equivalent P V (k.apply Q) (k.apply W)

/-- The frame and label assignment work for all positions on the same
maximal interval, including at the binary collisions. No change of scale. -/
def FixedOrbit (M : Masses) (P V Q W : Triple3) (D F : Set ℝ) (f g : ℝ → Triple3) : Prop :=
  ∃ k : Naming, k.body M=M ∧ Together P V (k.apply Q) (k.apply W) D F f (k.act g)

lemma FixedOrbit.start (h : FixedOrbit M P V Q W D F f g) : FixedStart M P V Q W := by
  obtain ⟨k,hk,_,O,x,y,hx,hy,_⟩ := h
  exact ⟨k,hk,O,x,y,hx,hy⟩

lemma FixedStart.orbit (h : FixedStart M P V Q W) (H : MaximalFlight M P V D f)
    (K : MaximalFlight M Q W F g) : FixedOrbit M P V Q W D F f g := by
  obtain ⟨k,hk,he⟩ := h
  have L := k.maximal K
  rw [hk] at L
  exact ⟨k,hk,(together_iff H L (regular_launch H) (regular_launch L)).mpr he⟩

lemma FixedStart.same (h : FixedStart M P V Q W) : SameStart M M P V Q W := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨1,M,k,⟨one_pos,by simp,by simp,by simp,by simp⟩,hk,by simpa only [one_smul]⟩

lemma FixedOrbit.same (h : FixedOrbit M P V Q W D F f g) :
    SameOrbit M M P V Q W D F f g := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨1,M,k,⟨one_pos,by simp,by simp,by simp,by simp⟩,hk,by simp only [one_smul]; exact he⟩

lemma FixedOrbit.record (h : FixedOrbit M P V Q W D F f g) (H : MaximalFlight M P V D f)
    (K : MaximalFlight M Q W F g) : Signal.SameRecord M M D F f g :=
  h.start.same.record H K (regular_launch H) (regular_launch K)

theorem history_start (H : MaximalFlight M P V D f)
    (h : ∃ P' V' g', Renamed M Q W g M P' V' g' ∧ MaximalFlight M P' V' F g' ∧
      History M D F f g') : FixedStart M P V Q W := by
  obtain ⟨X,Z,v,hr,L,hh⟩ := h
  obtain ⟨k,hk,hu,hv,_⟩ := hr.permutation
  exact ⟨k,hk,by rw [hu,hv];exact hh.frame H L⟩

lemma FixedOrbit.named (h : FixedOrbit M P V Q W D F f g)
    (hab : M.m₁≠M.m₂) (hac : M.m₁≠M.m₃) (hbc : M.m₂≠M.m₃) :
    Together P V Q W D F f g := by
  obtain ⟨k,hk,he⟩ := h
  cases k with
  | abc => exact he
  | bca | bac => exact (hab (congrArg Masses.m₁ hk.symm)).elim
  | cab | cba => exact (hac (congrArg Masses.m₁ hk.symm)).elim
  | acb => exact (hbc (congrArg Masses.m₂ hk.symm)).elim

end ThreeBody.Space.Tidal.LongRange.Impact
