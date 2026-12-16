module

public import ThreeBody.SpatialCongruenceOrbit

/-! # Detecting planar relative data -/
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

variable {S : Submodule ℝ E}

/-- The two relative positions and their velocities belong to one vector
plane. Its location, orientation and possible degeneracy are unrestricted. -/
def Planar (P V : Triple3) :=
  ∃ S : Submodule ℝ E, Module.finrank ℝ S ≤ 2 ∧ a P ∈ S ∧ b P ∈ S ∧ a V ∈ S ∧ b V ∈ S

def det3 (A B C X Y Z : ℝ) := (A*C-B^2)*Z - (C*X^2-2*B*X*Y+A*Y^2)

lemma annihilate {A B C X Y Z r s t : ℝ}
    (hr : A*r+B*s+X*t=0) (hs : B*r+C*s+Y*t=0) (ht : X*r+Y*s+Z*t=0)
    (hn : det3 A B C X Y Z ≠ 0) : r=0 ∧ s=0 ∧ t=0 := by
  have aux (u : ℝ) (h : det3 A B C X Y Z * u = 0) :=
    (mul_eq_zero.mp h).resolve_left hn
  refine ⟨aux _ ?_,aux _ ?_,aux _ ?_⟩ <;> unfold det3
  · linear_combination (C*Z-Y^2)*hr + (X*Y-B*Z)*hs + (B*Y-C*X)*ht
  · linear_combination (X*Y-B*Z)*hr + (A*Z-X^2)*hs + (B*X-A*Y)*ht
  linear_combination (B*Y-C*X)*hr + (B*X-A*Y)*hs + (A*C-B^2)*ht

theorem dependent (hd : Module.finrank ℝ S ≤ 2) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    det3 ⟪x,x⟫ ⟪x,y⟫ ⟪y,y⟫ ⟪x,z⟫ ⟪y,z⟫ ⟪z,z⟫ = 0 := by
  let p : Fin 3 → S := ![⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩]
  have h : ¬LinearIndependent ℝ p := by
    intro H
    have := H.fintype_card_le_finrank.trans hd
    simp at this
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨l,hl,i,hi⟩ := h
  have he : l 0 • x + l 1 • y + l 2 • z = 0 := by
    simpa [p,Fin.sum_univ_three] using congrArg S.subtype hl
  have proj (w : E) : ⟪w,x⟫*l 0 + ⟪w,y⟫*l 1 + ⟪w,z⟫*l 2 = 0 := by
    have hh : ⟪w,l 0 • x + l 1 • y + l 2 • z⟫ = 0 := by rw [he,inner_zero_right]
    simpa only [inner_add_right,real_inner_smul_right,mul_comm] using hh
  have hh := proj y
  have hh' := proj z
  rw [real_inner_comm x y] at hh
  rw [real_inner_comm x z,real_inner_comm y z] at hh'
  by_contra hn
  obtain ⟨h₁,h₂,h₃⟩ := annihilate (proj x) hh hh' hn
  fin_cases i <;> simp_all

end ThreeBody.Space.Congruence
