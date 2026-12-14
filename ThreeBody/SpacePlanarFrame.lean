module

public import ThreeBody.SpatialBurrauRobust

/-! # Isometric plane embedding and reflection for Newton’s equations. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau.Planar

open Seven (initial masses)
variable {D : Set ℝ} {Q V : Triple3} {F : ℝ → Triple3} {s t : ℝ}

abbrev Point := EuclideanSpace ℝ (Fin 2)
abbrev State := Bodies Point

def pt (x y : ℝ) : Point := WithLp.toLp 2 ![x,y]

def includeXY : Point →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Seven.vector (p 0) (p 1) 0
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp [Seven.vector]
      map_smul' := by
        intro c p
        ext i
        fin_cases i <;> simp [Seven.vector] }

def forgetZ : E →L[ℝ] Point :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => pt (x 0) (x 1)
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp [pt]
      map_smul' := by
        intro c p
        ext i
        fin_cases i <;> simp [pt] }

def mirror : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Seven.vector (x 0) (x 1) (-x 2)
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp [Seven.vector,add_comm]
      map_smul' := by
        intro c p
        ext i
        fin_cases i <;> simp [Seven.vector] }

lemma embed_norm (p : Point) : ‖includeXY p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm3,←real_inner_self_eq_norm_sq p,PiLp.inner_apply,Fin.sum_univ_two]
  change (p 0)^2+(p 1)^2+(0:ℝ)^2 = _
  simp [pow_two]

lemma mirror_norm (x : E) : ‖mirror x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm3,norm3]
  change (x 0)^2+(x 1)^2+(-x 2)^2 = _
  simp

lemma forget_include (p : Point) : forgetZ (includeXY p) = p := by
  ext i
  fin_cases i <;> rfl

lemma include_forget (x : E) (h : mirror x = x) : includeXY (forgetZ x) = x := by
  have hz : -x 2 = x 2 := congrArg (fun y : E => y 2) h
  ext i
  fin_cases i
  · rfl
  · rfl
  change 0 = x 2
  linarith only [hz]

def start : State := (pt 1 3,pt (-2) (-1),pt 1 (-1))

end Burrau.Planar

end ThreeBody.Space
