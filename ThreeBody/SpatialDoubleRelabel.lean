module

public import ThreeBody.SpatialDoubleTwo

/-! # Putting either observed collision into the last two slots -/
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
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Naming

def rewind : Naming → Naming
  | .abc => .cab
  | .bca => .abc
  | .cab => .bca
  | .acb => .bac
  | .bac => .cba
  | .cba => .acb

def advance : Naming → Naming
  | .abc => .bca
  | .bca => .cab
  | .cab => .abc
  | .acb => .bac
  | .bac => .cba
  | .cba => .acb

lemma out_body (k : Naming) (M : Masses) :
    k.rewind.body M=masses (masses (k.body M)) := by cases k <;> rfl

lemma out_apply (k : Naming) (Q : Triple3) :
    k.rewind.apply Q=labels (labels (k.apply Q)) := by cases k <;> rfl

lemma in_body (k : Naming) (M : Masses) :
    k.advance.body M=k.body (masses M) := by cases k <;> rfl

lemma in_apply (k : Naming) (Q : Triple3) :
    k.advance.apply Q=k.apply (labels Q) := by cases k <;> rfl

end Naming

lemma SameStart.unrotate_left (h : SameStart (masses M) N (labels P) (labels V) Q W) :
    SameStart M N P V Q W := by
  obtain ⟨r,B,k,hs,hk,O,x,y,hx,hy⟩ := h
  refine ⟨r,B,k.rewind,hs,?_,O,x,y,?_,?_⟩
  · rw [Naming.out_body,hk]
    rfl
  · rw [Naming.out_apply,←hx]
    rfl
  rw [Naming.out_apply,←hy]
  rfl

lemma SameStart.unrotate_right (h : SameStart M (masses N) P V (labels Q) (labels W)) :
    SameStart M N P V Q W := by
  obtain ⟨r,B,k,hs,hk,O,x,y,hx,hy⟩ := h
  have hB : Scale r N (masses (masses B)) :=
    ⟨hs.pos,hs.three,hs.one,hs.two,hs.grav⟩
  refine ⟨r,_,k.advance,hB,?_,O,x,y,?_,?_⟩
  · rw [Naming.in_body]
    exact hk
  · rw [Naming.in_apply]
    exact hx
  rw [Naming.in_apply]
  exact hy

lemma Cycled.left {A : Masses} {X Y : Triple3} {u : ℝ → Triple3}
    (a : Cycled M P V f A X Y u) (h : SameStart A N X Y Q W) :
    SameStart M N P V Q W := by
  rcases a with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact h
  · exact h.unrotate_left
  exact h.unrotate_left.unrotate_left

lemma Cycled.right {A : Masses} {X Y : Triple3} {u : ℝ → Triple3}
    (a : Cycled N Q W g A X Y u) (h : SameStart M A P V X Y) :
    SameStart M N P V Q W := by
  rcases a with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact h
  · exact h.unrotate_right
  exact h.unrotate_right.unrotate_right

end ThreeBody.Space.Tidal.LongRange.Impact
