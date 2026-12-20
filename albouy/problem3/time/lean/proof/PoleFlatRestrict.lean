import PoleFlatShift

/-! The clock obstruction pulls back along an invariant projection. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : PoleClock.Field E} {P : E →L[ℝ] E} {O : Set E} {f : ℝ × E → ℝ}


def Cut.field (u : Cut A P) : PoleClock.Field E where
  O := P ⁻¹' A.O
  op := A.op.preimage P.continuous
  K := A.K ∘ P
  a := A.a ∘ pass P
  B := A.B ∘ pass P
  ca := fun x h => (A.ca _ h).comp (f:=⇑(pass P)) (x:=(0,x)) (pass P).continuous.continuousAt
  cb := fun x h => (A.cb _ h).comp (f:=⇑(pass P)) (x:=(0,x)) (pass P).continuous.continuousAt
  ak := fun _ h => A.ak _ h
  ρ := A.ρ ∘ P
  an := A.an.comp (fun x _ => P.analyticAt x) (fun _ h => h)
  inv := fun _ h => A.inv _ h
  fixed := by
    intro x h
    unfold PoleClock.slope
    rw [fderiv_comp x (A.an _ h).differentiableAt P.differentiableAt, P.fderiv,
      ContinuousLinearMap.comp_apply, Function.comp_apply,u.fixed _ (u.idem _)]
    exact A.fixed _ h
  rest := by
    intro x h
    rw [fderiv_comp x (A.an _ h).differentiableAt P.differentiableAt, P.fderiv,
        ContinuousLinearMap.comp_apply, Function.comp_apply,
        u.source (pass P (0,x)) (u.idem x)]
    exact A.rest _ h
  j := A.j ∘ P
  asym := fun _ h => A.asym _ h
  effect := fun _ h => A.effect _ h
  turns := u.returns

theorem Cut.transport (u : Cut A P) (w : ℝ × E) :
    pass P (u.field.flow w) = A.flow (pass P w) := by
  apply Prod.ext
  · rfl
  change P (A.K (P w.2) + w.1^2 • A.B (pass P w)) = _
  rw [map_add,map_smul,u.fixed _ (u.idem _), u.source (pass P w) (u.idem _)]
  rfl

theorem Cut.tangent (u : Cut A P) {w : ℝ × E}
    (d : DifferentiableAt ℝ f (pass P w)) :
    u.field.act (f ∘ pass P) w = A.act f (pass P w) := by
  unfold PoleClock.Field.act PoleClock.slope
  rw [fderiv_comp w d (pass P).differentiableAt,(pass P).fderiv,
    ContinuousLinearMap.comp_apply,u.transport]

end
end Three.PoleFlat
