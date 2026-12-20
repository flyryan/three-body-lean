module

public import VelocityTriangle.Bisectors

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

/-- One scalar distinguishing the branches using only the four positions. -/
def reading (e:Fin 4 ≃ ι) (q:Four.Row ι ℝ) : ℝ :=
  (q (e 1)-q (e 0)) ⬝ᵥ (q (e 2)-q (e 3))

lemma reading_push {x:Four.Row ι ℝ} (e:Fin 4 ≃ ι) (o:Ortho d f n) (g:V ℝ) :
    reading e (push d f n g x)=reading e x := by
  unfold reading
  rw [push_diff,push_diff,axes_dot o]

lemma reading_transport (e:Fin 4 ≃ ι) (x:Four.Row (Fin 4) ℝ) :
    reading e (transport e x)=reading (Equiv.refl (Fin 4)) x := by
  simp [reading]

lemma reading_half (x:Chart) :
    reading (Equiv.refl (Fin 4)) (lift x)=0 := by
  simp [reading,lift,dotProduct,Fin.sum_univ_succ]

variable [Fintype ι] [DecidableEq ι]

lemma realize_half (e:Fin 4 ≃ ι) (mass:∀ i,0<M i) (r:Four.Row ι ℝ)
    (s:r (e 1)=r (e 0)) (t:(r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0))≠0)
    (a:M (e 2)=M (e 3)) (l:len (r (e 2)-r (e 0))=len (r (e 3)-r (e 0))) :
    ∃ T q v, Future M T q v r ∧ ∀ t∈Ioi T,reading e (q t)=0 := by
  obtain ⟨x,y,d,f,n,_,b,o,j,k⟩:=frame t l
  obtain ⟨T,X,Y,P,H,R,U,V₀,V₁,_⟩:=
    rise (d:=x) (mass (e 0)) (mass (e 1)) (mass (e 2)) b
  have g:M ∘ e=![M (e 0),M (e 1),M (e 2),M (e 2)] := by
    funext i
    fin_cases i <;> simp [a]
  rw [←g] at H
  have u:Future (M ∘ e) T (fun t=>lift (X t)) (fun t=>lift (Y t))
      (lift (triangle x y)):=⟨P,H,R,U,V₀,V₁⟩
  have F:=Future.label e (u.rotate o (r (e 0)))
  have i:transport e (push d f n (r (e 0)) (lift (triangle x y)))=r := by
    funext i
    obtain ⟨h,rfl⟩:=e.surjective i
    rw [labelled,landed,j,k,sub_add_cancel,sub_add_cancel]
    fin_cases h <;> simp [s]
  rw [i] at F
  refine ⟨_,_,_,F,?_⟩
  intro t _
  rw [reading_transport,reading_push _ o,reading_half]

lemma Future.attraction {T G:ℝ} {m:ι→ℝ} {r:Four.Row ι ℝ}
    (a:Future (fun i=>G*m i) T q p r) (t:ℝ) (j:t∈Ioi T) (i:ι) :
    HasDerivAt (fun s=>p s i)
      (∑ l ∈ Finset.univ.erase i, ((G*m l) / (√((q t l-q t i) ⬝ᵥ (q t l-q t i)))^3)
        • (q t l - q t i)) t := by
  rw [←Four.acceleration_formula]
  exact hasDerivAt_pi.mp (a.physical.second t j) i

end VelocityTriangle
