module

public import Rotor.Motion

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

open Outbound ParabolicEscape
variable [Fintype ι] [DecidableEq ι]

/-- Existence with a given limiting height in the direction normal to
the velocity plane. The type is detected by one scalar from the positions. -/
def Target (M : ι → ℝ) (e : Fin 4 ≃ ι) (b : Bool)
    (r : Four.Row ι ℝ) (n : V ℝ) (h : ℝ) : Prop :=
  ∃ T q v, Future M T q v r ∧
    (∀ t ∈ Ioi T, reading e (q t) = 0 ↔ b = false) ∧
    Tendsto (fun t=>edge e (q t) ⬝ᵥ n) atTop (𝓝 h)

omit [Fintype ι] [DecidableEq ι] in
lemma height_push (e : Fin 4 ≃ ι) (k : Ortho d f n) (g : V ℝ) (x : Four.Row (Fin 4) ℝ) :
    edge e (transport e (push d f n g x)) ⬝ᵥ n = (x 2) 2 - (x 0) 2 := by
  rw [edge,labelled,labelled,push_diff,axes_apply]
  simp only [add_dotProduct,smul_dotProduct,k.ez,k.fz,k.nn,smul_eq_mul,
    mul_one,mul_zero,zero_add,Pi.sub_apply]

lemma Frame.one_half (u : Frame e false r a w d f n)
    (p : ∀ i,0<M i) (s : M (e 2)=M (e 3)) : Target M e false r n 1 := by
  obtain ⟨T,X,Y,P,H,R,U,V₀,V₁,i,_⟩:=rise (d:=a) (p (e 0)) (p (e 1)) (p (e 2)) u.speed
  have g:M ∘ e=![M (e 0),M (e 1),M (e 2),M (e 2)] := by
    funext i
    fin_cases i <;> simp [s]
  rw [←g] at H
  have v:Future (M ∘ e) T (fun t=>lift (X t)) (fun t=>lift (Y t))
      (lift (triangle a w)):=⟨P,H,R,U,V₀,V₁⟩
  have F:=Future.label e (v.rotate u.basis (r (e 0)))
  have k:transport e (push d f n (r (e 0)) (lift (triangle a w)))=r := by
    funext i
    obtain ⟨l,rfl⟩:=e.surjective i
    rw [labelled,landed,←u.first,←show r (e 3)-r (e 0)=a • d-w • f from u.other,
      sub_add_cancel,sub_add_cancel]
    fin_cases l <;> simp [u.same]
  rw [k] at F
  refine ⟨_,_,_,F,?_,?_⟩
  · intro t _
    rw [reading_transport,reading_push _ u.basis,reading_half]
    simp
  · apply i.congr'
    filter_upwards with t
    rw [height_push e u.basis]
    simp [lift]

end Rotor
