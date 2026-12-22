import PhaseUnionFinal

/-! At an equilateral launch the two Gram matrices are proportional. -/
namespace Three.PhaseExclusion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ}


lemma diagonal (q u : Point) (t : Edge) :
    Axial.H t q ⋆₃ Axial.H t u=
      2*(B (Axial.left t) q ⋆₃ B (Axial.left t) u)+
      2*(B (Axial.right t) q ⋆₃ B (Axial.right t) u)-
      B t q ⋆₃ B t u := by
  cases t <;> simp only [Axial.left,Axial.right,B,Axial.H,sides,dot_add,add_dot,dot_sub,sub_dot]
    <;> ring

lemma scale (h : ∀ e f,B e q ⋆₃ B e u=B f q ⋆₃ B f u) (t : Edge) :
    Axial.H t q ⋆₃ Axial.H t u=3*(B t q ⋆₃ B t u) := by
  rw [diagonal,h _ t,h (Axial.right t) t]
  ring

lemma square (h : ∀ e f,RealPhase.dist q e=RealPhase.dist q f) (t : Edge) :
    Axial.H t q ⋆₃ Axial.H t q=3*(B t q ⋆₃ B t q) := by
  apply scale
  intro e f
  rw [B,B,←Axial.length,←Axial.length,h e f]

lemma angular_squared (z : IsoEqual.test r) (t : Edge) :
    let a:=B t r.1.pair ×₃ B t r.2.pair
    let d:=Axial.H t r.1.pair ×₃ Axial.H t r.2.pair
    d ⋆₃ d=9*(a ⋆₃ a) := by
  dsimp only
  have k (e f) : B e r.1.pair ⋆₃ B e r.2.pair=B f r.1.pair ⋆₃ B f r.2.pair:=by
    rw [B,B,B,B,Axial.edge,Axial.edge,Axial.edge,Axial.edge]
    exact z.2.1 e f
  rw [cross_sq,cross_sq,square z.1,square z.2.2,scale k]
  ring

end
end Three.PhaseExclusion
