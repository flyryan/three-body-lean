module

public import ParabolicEscape.Example

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix
open Tilt
variable {ι:Type} [Fintype ι] [DecidableEq ι] {G:ℝ} {m:ι→ℝ} {I:Set ℝ}

/-- One repeated velocity and two single velocities in a triangle.
    Labels in the permutation are numbered starting at zero. The
    motion is only required on an open future interval. -/
def admits (e:Fin 4 ≃ ι) (G:ℝ) (m:ι→ℝ) : Prop :=
    ∃ (T:ℝ) (q v:ℝ→Four.Row ι ℝ) (u:Four.Row ι ℝ),
      (∀t∈Ioi T, Four.Apart (q t)) ∧
      (∀t∈Ioi T, HasDerivAt q (v t) t) ∧
      (∀t∈Ioi T,∀l,HasDerivAt (fun s=>v s l)
        (∑ r ∈ Finset.univ.erase l, ((G*m r) / (√((q t r-q t l) ⬝ᵥ (q t r-q t l)))^3)
          • (q t r - q t l)) t) ∧
      Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u) ∧
      u (e 1)=u (e 0) ∧
      ((u (e 2)-u (e 0)) ⨯₃ (u (e 3)-u (e 0)))≠0 ∧
      (∀ᶠ t in atTop,∃n:V ℝ,n≠0 ∧ ∀l r,(q t l-q t r) ⬝ᵥ n=0) ∧
      ¬Four.Plane (Ioi T) q

theorem realize (e:Fin 4 ≃ ι) (g:0<G) (p:∀ l,0<m l)
    (d:m (e 2)=m (e 3)) : admits e G m := by
  obtain ⟨T,q,v,_,H,b,c,s,_⟩:=model e g p d
  refine ⟨T,q,v,transport e (lift rays),H.apart,H.first,?_,s,?_,?_,?_,c⟩
  · intro t j l
    rw [←Four.acceleration_formula]
    exact hasDerivAt_pi.mp (H.second t j) l
  · simp [lift,rays]
  · simpa only [labelled] using
      (show (lift rays 2-lift rays 0) ⨯₃ (lift rays 3-lift rays 0)≠0 from spread)
  · exact (eventually_gt_atTop T).mono fun t j=>b t j

end ParabolicEscape
