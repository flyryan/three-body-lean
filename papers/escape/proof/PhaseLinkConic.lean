import PhaseAnchorFinal

/-! A rational coordinate on the signed equation for the base and the doubled altitude. -/
namespace Three.PhaseLink
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ : ℝ→ℝ} {η : ℝ}

def altitude (A η : ℝ) := A * (η - η⁻¹) / 2
def side (A η : ℝ) := A * (η + η⁻¹) / 2

lemma equation (A : ℝ) (n : η≠0) :
    side A η^2=A^2+altitude A η^2 := by
  unfold altitude side
  field_simp
  ring

theorem coordinate (n : A≠0) (u : R^2=A^2+D^2) :
    ∃ η:ℝ, η≠0 ∧ altitude A η=D ∧ side A η=R := by
  have p:R+D≠0:=by
    intro g
    have q:R= -D:=eq_neg_of_add_eq_zero_left g
    rw [q,neg_sq] at u
    linarith only [u,sq_pos_of_ne_zero n]
  refine ⟨(R+D)/A,div_ne_zero p n,?_,?_⟩
  · unfold altitude
    field_simp
    linear_combination u
  unfold side
  field_simp
  linear_combination -u

lemma altitude_reg (a : Regular f₁) (y : Regular f₂) (p : f₂ 0≠0) (q : f₂ 1≠0) :
    Regular (fun s=>altitude (f₁ s) (f₂ s)) :=
  (a.mul (y.sub (y.inv p q))).div (Regular.const 2) two_ne_zero two_ne_zero

lemma side_reg (a : Regular f₁) (y : Regular f₂) (p : f₂ 0≠0) (q : f₂ 1≠0) :
    Regular (fun s=>side (f₁ s) (f₂ s)) :=
  (a.mul (y.add (y.inv p q))).div (Regular.const 2) two_ne_zero two_ne_zero

end
end Three.PhaseLink
