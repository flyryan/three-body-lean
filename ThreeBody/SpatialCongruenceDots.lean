module

public import ThreeBody.SpatialCongruenceGram

/-! # The single free entry in the matrix of scalar products -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection (Frame.send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}


/-- Index the two directed position edges and their relative velocities. -/
def vectors (P V : Triple3) : Fin 4 → E := ![a P,b P,a V,b V]

def half (P V Q W : Triple3) := (skew P V - skew Q W)/2

def entry (i j : Fin 4) (t : ℝ) : ℝ :=
  if i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0 then t
  else if i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 then -t else 0

lemma last (P : Triple3) : c P = -(a P + b P) := by
  unfold a b c
  abel

/-- With the nine readings fixed the Gram matrix depends affinely on one scalar. -/
theorem difference (h : rows P V = rows Q W) (i j : Fin 4) :
    ⟪vectors P V i,vectors P V j⟫ - ⟪vectors Q W i,vectors Q W j⟫ =
      entry i j (half P V Q W) := by
  simp only [rows,data,Prod.mk.injEq] at h
  rcases h with ⟨⟨aa,av,vv⟩,⟨bb,bw,ww⟩,cc,cw,zz⟩
  simp only [last,inner_neg_left,inner_neg_right,inner_add_left,
    inner_add_right] at cc cw zz
  rw [real_inner_comm (a P) (b P),real_inner_comm (a Q) (b Q)] at cc
  rw [real_inner_comm (a V) (b V),real_inner_comm (a W) (b W)] at zz
  rw [real_inner_comm (a V) (b P),real_inner_comm (a W) (b Q)] at cw
  have ab : ⟪a P,b P⟫ = ⟪a Q,b Q⟫ := by linarith only [aa,bb,cc]
  have vw : ⟪a V,b V⟫ = ⟪a W,b W⟫ := by linarith only [vv,ww,zz]
  have aw : ⟪a P,b V⟫ - ⟪a Q,b W⟫ = half P V Q W := by
    unfold half skew
    linarith only [av,bw,cw]
  have vb : ⟪a V,b P⟫ - ⟪a W,b Q⟫ = -half P V Q W := by
    unfold half skew
    linarith only [av,bw,cw]
  simp only [real_inner_self_eq_norm_sq] at aa bb vv ww
  fin_cases i <;> fin_cases j <;>
    simp [vectors,entry,aa,bb,vv,ww,ab,av,bw,vw,aw,vb,real_inner_comm (a P) (b P),
      real_inner_comm (a Q) (b Q),real_inner_comm (a P) (a V),real_inner_comm (a Q) (a W),
      real_inner_comm (b P) (b V),real_inner_comm (b Q) (b W),
      real_inner_comm (a V) (b V),real_inner_comm (a W) (b W),
      real_inner_comm (a P) (b V),real_inner_comm (a Q) (b W),
      real_inner_comm (a V) (b P),real_inner_comm (a W) (b Q)]

theorem gram (h : rows P V = rows Q W) (hs : skew P V = skew Q W) :
    ∀ i j, ⟪vectors P V i,vectors P V j⟫ = ⟪vectors Q W i,vectors Q W j⟫ := by
  intro i j
  apply sub_eq_zero.mp
  rw [difference h]
  simp [entry,half,hs]

end ThreeBody.Space.Congruence
