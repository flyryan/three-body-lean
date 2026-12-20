import FamilyPosition

/-! A change to the unrestricted directions or from a fixed plane
to varying directions is already visible to position polynomials. -/
namespace Three.RealPhase.Data.Family.Pos
noncomputable section
open Restriction MvPolynomial
variable {m : Data} {S T : Set Snapshot} {h : ℝ} {r : Snapshot}

def radial (t : ℝ) : Normals →+* Normals :=
  eval₂Hom C ((C t : Normals) • (X : V Normals))

lemma read (t : ℝ) (n : V ℝ) : (eval n).comp (radial t)=eval (t • n) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,radial,eval₂Hom_C,eval_C,eval_C]
  intro i
  rw [RingHom.comp_apply,radial,eval₂Hom_X',eval_X,Pi.smul_apply,smul_eq_mul,
    map_mul,eval_C,eval_X,Pi.smul_apply,smul_eq_mul]

lemma transfer (a : positionEquations S≤positionEquations T) (b : planeRelation S) :
    planeRelation T := by
  obtain ⟨F,x,v⟩ := b
  refine ⟨F,x,?_⟩
  intro r j t
  have e (z : Snapshot) : eval z.1.pair (atArea (radial t F))=eval (t • area z) F := by
    rw [pair_eq,eval_area,←RingHom.comp_apply,read]
    rfl
  have f : atArea (radial t F)∈positionEquations S := by
    intro z k
    rw [e]
    exact v _ k t
  rw [show (r.1.b-r.1.a) ×₃ (r.1.c-r.1.b)=area r from rfl,←e]
  exact a f _ j

lemma same_fixed (a : positionEquations S≤positionEquations T) (b : onePlane S)
    (g : Preserved m h T) (j : r∈S) (i : S ⊆ T) (v : area r≠0) : onePlane T := by
  refine ⟨area r,v,common g.level g.prime (i j) v ?_⟩
  intro y k
  apply tilt_real v
  funext l
  let F : Normals := ((C ∘ area r) ×₃ X) l
  have e (z : Snapshot) : eval z.1.pair (atArea F)=(area r ×₃ area z) l := by
    rw [pair_eq,eval_area]
    have u := map_cross (eval (area z)) (C ∘ area r) X
    rw [show eval (area z) ∘ (C ∘ area r)=area r from funext fun _ => eval_C _,
      show eval (area z) ∘ X=area z from funext fun _ => eval_X _] at u
    exact congrFun u l
  have f : atArea F∈positionEquations S := by
    intro z w
    obtain ⟨c,d⟩ := Restriction.parallel v (at_normal b j _ w)
    rw [e,d,cross_scaled,cross_self,smul_zero]
    rfl
  exact (e y).symm.trans (a f _ k)

end
end Three.RealPhase.Data.Family.Pos
