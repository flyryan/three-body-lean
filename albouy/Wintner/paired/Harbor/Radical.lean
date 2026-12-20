module

public import Harbor.Relation

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
lemma observed (e : Admits (X ⨯₃ Y) H K L X A B) (f : Admits (X ⨯₃ Y) H K L Y C F)
    (g : Admits (X ⨯₃ Y) H K L Z U W) (mov : (X ⨯₃ Y) ⨯₃ H≠0) :
    lineRule X A B Y C F Z U W := by
  refine ⟨g.1,?_,compatibility e f g mov⟩
  have h := (g.sub (e.fit_plane f g.1 (free_left mov))).2.2.1
  rwa [sub_self,dotProduct_zero,zero_add] at h

lemma radical (nz : X ⨯₃ Y≠0) (p : 0<c)
    (a : lineRule X (d • X) 0 Y (d • Y) 0 Z U ((-c) • Z)) :
    Z ⨯₃ U = 0 := by
  obtain ⟨r,s,u⟩:=a
  change (X ⨯₃ Y) ⬝ᵥ (U - fit X Y Z (d • X) (d • Y))=0 at s
  have ez : fit X Y Z (0:V ℝ) 0=0 := by simp [fit]
  rw [fit_scale X Y,project nz r] at s
  rw [ez,sub_zero,fit_scale X Y,project nz r,fit_scale X Y,project nz s] at u
  rw [map_sub,map_smul,map_smul,map_smul,cross_self,
      smul_zero,smul_zero,sub_zero] at u
  have h:=(smul_eq_zero.mp u).resolve_left (neg_ne_zero.mpr p.ne')
  rwa [← cross_anticomm Z,map_sub,map_smul,cross_self,smul_zero,sub_zero,neg_eq_zero] at h

end Harbor
