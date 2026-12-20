module

public import VelocityTriangle.Mode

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

lemma switch (o:Ortho d f n) : Ortho f d (f ⨯₃ d) := by
  refine ⟨o.fn,o.en,?_,o.fe,dot_normal _ _,dot_normal' _ _,?_⟩
  · rw [cross_dot_cross,o.fn,o.en,o.fe];ring
  · rw [cross_cross_eq_smul_sub_smul,o.fn,o.ef,one_smul,zero_smul,sub_zero]

lemma transverse (a b z:ℝ) (g d f n:V ℝ) (i:Fin 4) :
    push f d n (g+(z*a) • d) (Facing.points z (triangle b a)) i =
      ![g,g,a • d+b • f+g,a • d-b • f+g] i := by
  fin_cases i <;> simp [push,axes_apply,Facing.points,triangle] <;>module

/-- The separating line through the slow pair can be perpendicular to
    the bisector, provided both masses of that pair agree. -/
theorem realize_reflection [Fintype ι] [DecidableEq ι] (e:Fin 4 ≃ ι)
    (mass:∀ i,0<M i) (r:Four.Row ι ℝ)
    (s:r (e 1)=r (e 0)) (t:(r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0))≠0)
    (a:M (e 2)=M (e 3)) (l:len (r (e 2)-r (e 0))=len (r (e 3)-r (e 0)))
    (a₀:M (e 0)=M (e 1)) :
    ∃ T q v, Future M T q v r ∧ ∀ t∈Ioi T,0<reading e (q t) := by
  obtain ⟨x,y,d,f,n,h,b,o,j,k⟩:=frame t l
  obtain ⟨T,X,Y,P,w⟩:=Facing.reflect (mass (e 0)) (mass (e 2)) b h
  have g:M ∘ e=![M (e 0),M (e 0),M (e 2),M (e 2)] := by
    funext i
    fin_cases i <;> simp [a,a₀]
  rw [←g] at P
  let z:=M (e 2)/(M (e 0)+M (e 2))
  let u:=r (e 0)+(z*x) • d
  have F:=Future.label e (P.rotate (switch o) u)
  have i:transport e (push f d (f ⨯₃ d) u (Facing.points z (triangle y x)))=r := by
    funext i
    obtain ⟨v,rfl⟩:=e.surjective i
    rw [labelled,transverse,j,k,sub_add_cancel,sub_add_cancel]
    fin_cases v <;> simp [s]
  rw [i] at F
  refine ⟨_,_,_,F,?_⟩
  intro v k
  rw [reading_transport,reading_push _ (switch o),reading_reflection]
  exact mul_pos (mul_pos (by norm_num) (w v k).1) (w v k).2

end VelocityTriangle
