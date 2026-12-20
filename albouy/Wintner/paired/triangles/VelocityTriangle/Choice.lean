module

public import VelocityTriangle.Transverse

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

variable [Fintype ι] [DecidableEq ι] {T:ℝ} {m:ι→ℝ} {G:ℝ}

lemma Future.identify (e:Fin 4 ≃ ι) (g:0<G) (mass:∀ i,0<m i) (r:Four.Row ι ℝ)
    (s:r (e 1)=r (e 0)) (t:(r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0))≠0)
    (H:Future (fun i=>G*m i) T q p r) :
    ∃! b:Bool, Mode m e b (Ioi T) q p := by
  exact (diagnose e g mass isOpen_Ioi isPreconnected_Ioi H.physical.apart
    H.physical.first H.attraction (eventually_gt_atTop T) H.linear s t
    ((eventually_gt_atTop T).mono H.planar) H.changes).2.2

/-- Prescribe the common velocity of the pair, the other two velocities
and which symmetry occurs. The repeated velocity must be the apex of an
isosceles triangle. Its two bodies may have different masses only for
the half-turn, b=false. -/
theorem choice (e:Fin 4 ≃ ι) (g:0<G) (mass:∀ i,0<m i)
    (r:Four.Row ι ℝ) (s:r (e 1)=r (e 0))
    (t:(r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0))≠0) (b:Bool) :
    (∃ T q v, Future (fun i=>G*m i) T q v r ∧ Mode m e b (Ioi T) q v) ↔
      m (e 2)=m (e 3) ∧ len (r (e 2)-r (e 0))=len (r (e 3)-r (e 0)) ∧
      (b=true → m (e 0)=m (e 1)) := by
  constructor
  · rintro ⟨T,q,v,H,A⟩
    obtain ⟨a,j⟩:=required e g mass r s t H
    exact ⟨a,j,A.matched⟩
  rintro ⟨i,k,h⟩
  cases b
  · obtain ⟨T,q,v,H,L⟩:=realize_half e (fun j=>mul_pos g (mass j)) r s t (congrArg (G*·) i) k
    obtain ⟨b,A,_⟩:=H.identify e g mass r s t
    obtain ⟨u,l⟩:=exists_gt T
    have m₀:b=false:=(A.equivalent u l).1.mp (L u l)
    exact ⟨T,q,v,H,m₀ ▸ A⟩
  · obtain ⟨T,q,v,H,L⟩:=realize_reflection e (fun j=>mul_pos g (mass j)) r s t
      (congrArg (G*·) i) k (congrArg (G*·) (h rfl))
    obtain ⟨b,A,_⟩:=H.identify e g mass r s t
    obtain ⟨u,l⟩:=exists_gt T
    have m₀:b=true:=by
      cases b
      · exact False.elim ((L u l).ne' ((A.equivalent u l).1.mpr rfl))
      · rfl
    exact ⟨T,q,v,H,m₀ ▸ A⟩

end VelocityTriangle
