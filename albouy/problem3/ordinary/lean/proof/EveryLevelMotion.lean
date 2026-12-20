import EveryLevelAll

/-! Equations on arbitrary ordinary Newtonian arcs and in centered Cartesian coordinates. -/
namespace Three.EveryLevel
noncomputable section
open RealPhase RealPhase.Data Filter Topology LevelChart
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


theorem on_motion (p : complete m h ℓ r) (a : m.CartesianMotion I Q V₀)
    (j : s ∈ I) (e : (Q s,V₀ s) = r) :
    equationsOf (Trace.arc I Q V₀) = equationsOf (m.shell h ℓ) ∧
    cartEquations (Trace.arc I Q V₀) = cartEquations (m.shell h ℓ) := by
  have u : equationsOf (Trace.arc I Q V₀) = equationsOf (m.shell h ℓ) := by
    rw [Trace.exact_ideal a j,e,p.2]
  exact ⟨u,by rw [cart_comap (Trace.valid a),cart_comap (m:=m)
    (show ∀ z ∈ m.shell h ℓ, m.Valid z from fun _ k => k.1),u]⟩

theorem single (p : complete m h ℓ r) : ScaleFinish.Single m r.1.pair r.2.pair := by
  intro I Q V₀ s a j x y
  have k := p.1
  have e : (Q s,V₀ s) = r := by
    have eq : relative (Q s,V₀ s) = relative r := Prod.ext x y
    have g := congrArg m.restore eq
    rwa [m.restore_rel (Trace.valid a _ (Trace.holds j)),m.restore_rel k.1] at g
  rw [ScaleField.shellAt,m.centered_body k.1.2.1,m.centered_body k.1.2.2,k.2.1,k.2.2]
  exact on_motion p a j e

theorem covers (p : complete m h ℓ r) : ScaleFamily.Covers m r :=
  ScaleFamily.covers p.1.1 (single p)

end
end Three.EveryLevel
