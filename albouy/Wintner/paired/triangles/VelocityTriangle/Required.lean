module

public import VelocityTriangle.Aim
public import ParabolicEscape.Answer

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

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma limit_image {R:Four.Row ι ℝ} {σ:Equiv.Perm ι} {L:V ℝ} {b:Bool}
    (s:Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 R)) (l:∀ᶠ t in atTop,Four.Linked σ L b (q t)) :
    Four.Linked σ L b R := by
  intro i j
  have g:=tendsto_pi_nhds.mp s
  have y:=(linearMove L b).continuous_of_finiteDimensional.continuousAt.tendsto.comp
    ((g (σ i)).sub (g (σ j)))
  refine tendsto_nhds_unique ((g i).sub (g j)) (y.congr' ?_)
  filter_upwards [l] with t k
  simp only [Function.comp_apply,Pi.smul_apply,←smul_sub,map_smul]
  exact congrArg (fun v=>t⁻¹ • v) (k i j).symm

lemma required {T G:ℝ} {m:ι→ℝ} (e:Fin 4 ≃ ι) (g:0<G) (mass:∀ i,0<m i)
    (r:Four.Row ι ℝ) (s:r (e 1)=r (e 0))
    (t:(r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0))≠0)
    (a:Future (fun i=>G*m i) T q p r) :
    m (e 2)=m (e 3) ∧ len (r (e 2)-r (e 0))=len (r (e 3)-r (e 0)) := by
  have all (i:ι):i=e 0 ∨ i=e 1 ∨ i=e 2 ∨ i=e 3 := by
    obtain ⟨k,rfl⟩:=e.surjective i
    fin_cases k <;> simp
  have l:=eventually_gt_atTop T
  have v:=a.physical
  obtain ⟨m₀,σ,L,b,_,_,i,_,j,_,_,rel⟩:=Tern.moving_plane g mass isOpen_Ioi
    isPreconnected_Ioi v.apart v.first a.attraction l a.linear
    (e.injective.ne (by decide : (0:Fin 4)≠1)) s all t (l.mono a.planar) a.changes
  have link:Four.Linked σ L b r:=limit_image a.linear (l.mono fun t h=>(rel t h).1)
  exact ⟨m₀,by rw [link (e 2) (e 0),move_length,i,j,apply_ite r,s,ite_self]⟩

/-- Prescribe every limiting velocity, including the common drift. -/
theorem criterion {G:ℝ} {m:ι→ℝ} (e:Fin 4 ≃ ι) (g:0<G) (mass:∀ i,0<m i)
    (r:Four.Row ι ℝ) (s:r (e 1)=r (e 0))
    (t:(r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0))≠0) :
    (∃ T q v, Future (fun i=>G*m i) T q v r) ↔
      m (e 2)=m (e 3) ∧ len (r (e 2)-r (e 0))=len (r (e 3)-r (e 0)) := by
  constructor
  · rintro ⟨T,q,v,a⟩
    exact required e g mass r s t a
  · rintro ⟨i,k⟩
    obtain ⟨T,q,v,h,_⟩:=realize_half e (fun j=>mul_pos g (mass j)) r s t (congrArg (G*·) i) k
    exact ⟨T,q,v,h⟩

end VelocityTriangle
