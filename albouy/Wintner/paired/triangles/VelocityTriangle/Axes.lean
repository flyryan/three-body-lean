module

public import VelocityTriangle.Rise

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}
open Tilt
variable {d f n u v w g : V ℝ} {ι:Type} {q p : ℝ→Four.Row ι ℝ} {M:ι→ℝ} {I:Set ℝ}

/-- Send the standard frame to an orthonormal triple. -/
def axes (d f n:V ℝ) : V ℝ →ₗ[ℝ] V ℝ where
  toFun v:=v 0 • d+v 1 • f+v 2 • n
  map_add' v w:=by simp only [Pi.add_apply,add_smul]; abel
  map_smul' c v:=by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,smul_smul]

lemma axes_apply (d f n u:V ℝ) :
    axes d f n u = u 0 • d + u 1 • f + u 2 • n := rfl

lemma axes_dot (o:Ortho d f n) (u v:V ℝ) :
    axes d f n u ⬝ᵥ axes d f n v=u ⬝ᵥ v := by
  simp only [axes_apply,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,o.ef,o.ne,o.nf,o.fe,o.ez,o.fz,o.en,o.fn,o.nn]
  simp [dotProduct,Fin.sum_univ_succ]
  ring

lemma axes_inj (o:Ortho d f n) : Function.Injective (axes d f n) := by
  intro u v h
  apply sub_eq_zero.mp
  apply Tilt.dot_eq_zero
  rw [←axes_dot o,map_sub,h,sub_self,zero_dotProduct]

lemma axes_onto (o:Ortho d f n) : Function.Surjective (axes d f n) := by
  intro u
  exact ⟨![u ⬝ᵥ d,u ⬝ᵥ f,u ⬝ᵥ n],(o.resolve u).symm⟩

lemma axes_len (o:Ortho d f n) (u:V ℝ) : len (axes d f n u)=len u := by
  rw [len,axes_dot o]; rfl

lemma square_frame (hu:u≠0) (hv:v≠0) (k:u ⬝ᵥ v=0) :
    Ortho (unit u) (unit v) (unit u ⨯₃ unit v) := by
  have e:unit u ⬝ᵥ unit v=0 := by
    simp [unit,smul_dotProduct,dotProduct_smul,k]
  have h:=unit_one hu
  have i:=unit_one hv
  have g:unit v ⬝ᵥ unit u=0:=(dotProduct_comm _ _).trans e
  refine ⟨h,i,?_,e,dot_normal _ _,dot_normal' _ _,?_⟩
  · rw [cross_dot_cross,h,i,e];ring
  · rw [cross_cross_eq_smul_sub_smul,h,g,one_smul,zero_smul,sub_zero]

end VelocityTriangle
