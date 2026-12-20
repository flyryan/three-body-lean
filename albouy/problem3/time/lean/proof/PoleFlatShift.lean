import PoleTimeFinal
import PlanarAllFinal

/-! A projection onto an invariant subspace and the lifted limiting cycles. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : PoleClock.Field E} {P : E →L[ℝ] E} {O : Set E} {f : ℝ × E → ℝ}


def pass (P : E →L[ℝ] E) := (ContinuousLinearMap.id ℝ ℝ).prodMap P

@[simp] theorem forwarded (P : E →L[ℝ] E) (w : ℝ × E) :
    pass P w = (w.1,P w.2) := rfl

theorem reflect (P : E →L[ℝ] E) (u : Ready O f) :
    Ready (P ⁻¹' O) (f ∘ pass P) := by
  induction u with
  | base a => exact .base (a.comp (fun x _ => P.analyticAt x) (fun _ h => h))
  | par => exact .par
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | inv _ n a => exact .inv a (fun x h => n _ h)
  | sqrt _ n a => exact .sqrt a (fun x h => n _ h)

structure Cut (A : PoleClock.Field E) (P : E →L[ℝ] E) : Prop where
  idem : ∀ x, P (P x) = P x
  fixed : ∀ x, P x = x → P (A.K x) = A.K x
  source : ∀ w : ℝ × E, P w.2 = w.2 → P (A.B w) = A.B w
  orbit : ∀ x ∈ A.O, P x = x → ∃ c : Cycle A.O A.K x,
    ∀ t, P (c.point t) = c.point t ∧ A.a (0,c.point t) = A.a (0,x) ∧
      A.j (c.point t) = A.j x

theorem Cut.returns (u : Cut A P) (x : E) (hx : P x ∈ A.O) :
    ∃ c : Cycle (P ⁻¹' A.O) (A.K ∘ P) x,
      ∀ t, A.a (0,P (c.point t)) = A.a (0,P x) ∧ A.j (P (c.point t)) = A.j (P x) := by
  obtain ⟨d,k⟩ := u.orbit _ hx (u.idem x)
  let y := fun t => d.point t + (x - P x)
  have eq (t) : P (y t) = d.point t := by
    simp [y,(k t).1,u.idem]
  let c : Cycle (P ⁻¹' A.O) (A.K ∘ P) x := {
    point := y
    date := d.date
    period := d.period
    start := by unfold y; rw [d.start]; abel
    finish := by unfold y; rw [d.finish]; abel
    gain := d.gain
    inside := by
      intro t
      change P (y t) ∈ A.O
      rw [eq]
      exact d.inside _
    path := fun t b => (d.path _ b).add analyticAt_const
    time := d.time
    run := by
      intro t
      rw [Function.comp_apply,eq]
      exact (d.run t).add_const _
  }
  exact ⟨c,fun t => by change A.a (0,P (y t)) = _ ∧ A.j (P (y t)) = _
                       rw [eq]
                       exact (k t).2⟩

end
end Three.PoleFlat
