module

public import ThreeBody.SpatialCongruencePlane

/-! # Projection identities for an equilateral planar launch -/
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


def FlatLaw (h a b u v w d : ℝ) (p q r : ℝ) :=
    3*h*p = 3*u^2+(w-v-d)^2 ∧
    3*a*q = 3*v^2+(u-w-d)^2 ∧
    3*b*r = 3*w^2+(v-u-d)^2

lemma sum_edges {U V W : E} (hs : W = -(U + V))
    (hv : ⟪V,V⟫ = ⟪W,W⟫) : ⟪U,V⟫ = -⟪U,U⟫/2 := by
  rw [hs,inner_neg_left,inner_neg_right,neg_neg,inner_add_left,inner_add_right,
    inner_add_right,real_inner_comm U V] at hv
  linarith only [hv]

/-- The velocity in the plane is determined by its projections on two edges.
In an equilateral triangle this yields an explicit square in the missing scalar. -/
lemma planar_formula {S : Submodule ℝ E} (hd : Module.finrank ℝ S ≤ 2)
    (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S)
    (hz : z = -(x + y)) (hw : w = -(u+v))
    (ha : ⟪x,x⟫ = ⟪y,y⟫) (hb : ⟪y,y⟫ = ⟪z,z⟫) (he : x ≠ 0) :
    3*⟪x,x⟫*⟪u,u⟫ = 3*⟪x,u⟫^2+
    (⟪z,w⟫-⟪y,v⟫-(⟪x,v⟫-⟪u,y⟫))^2 := by
  have h := dependent hd hx hy hu
  rw [det3,sum_edges hz hb,← ha] at h
  have hp : ⟪x,x⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; positivity
  apply mul_left_cancel₀ hp
  rw [hz,hw,inner_neg_left,inner_neg_right,neg_neg,inner_add_left x y,
    inner_add_right x u v,inner_add_right y u v,real_inner_comm y u]
  linear_combination 4*h

def Identity (P V : Triple3) :=
  FlatLaw ⟪a P,a P⟫ ⟪b P,b P⟫ ⟪c P,c P⟫ ⟪a P,a V⟫ ⟪b P,b V⟫ ⟪c P,c V⟫
    (skew P V) ⟪a V,a V⟫ ⟪b V,b V⟫ ⟪c V,c V⟫

lemma shift_d (P V : Triple3) : ⟪b P,c V⟫ - ⟪b V,c P⟫ = skew P V := by
  simp only [skew,last,inner_neg_right,inner_add_right,real_inner_comm (a P) (b V),
    real_inner_comm (a V) (b P),real_inner_comm (b P) (b V)]
  ring

lemma shift_e (P V : Triple3) : ⟪c P,a V⟫ - ⟪c V,a P⟫ = skew P V := by
  simp only [skew,last,inner_neg_left,inner_add_left,real_inner_comm (a P) (b V),
    real_inner_comm (a V) (b P),real_inner_comm (a P) (a V)]
  ring

lemma regular_iff : Equilateral P ↔ ⟪a P,a P⟫ = ⟪b P,b P⟫ ∧ ⟪b P,b P⟫ = ⟪c P,c P⟫ := by
  simp only [real_inner_self_eq_norm_sq]
  rfl

theorem identity (h : Planar P V) (he : Equilateral P) (ho : Sundman.ordinary P) :
    Identity P V := by
  obtain ⟨S,hd,ha,hb,hu,hv⟩ := h
  have hc : c P ∈ S := by rw [last];exact S.neg_mem (S.add_mem ha hb)
  have hw : c V ∈ S := by rw [last];exact S.neg_mem (S.add_mem hu hv)
  obtain ⟨hx,hy,hz⟩ := (ordinary_edges P).mp ho
  obtain ⟨h₁,h₂⟩ := regular_iff.mp he
  have h₃ := (h₁.trans h₂).symm
  have rot (Q : Triple3) : a Q = -(b Q+c Q) := by rw [last];abel
  have rot' (Q : Triple3) : b Q = -(c Q+a Q) := by rw [last];abel
  refine ⟨planar_formula hd ha hb hu (last P) (last V) h₁ h₂ hx,?_,?_⟩
  · rw [←shift_d]
    exact planar_formula hd hb hc hv (rot P) (rot V) h₂ h₃ hy
  rw [←shift_e]
  exact planar_formula hd hc ha hw (rot' P) (rot' V) h₃ h₁ hz

end ThreeBody.Space.Congruence
