import PhaseLiftFinal

/-! Recover the signed square roots without assuming distinct branches. -/
namespace Three.PhaseRoots
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ} {k a d g u₀ v₀ : ℝ}

lemma unsquare (u : u₀≠0) (v : v₀≠0) (g : k*u₀*v₀=c*v₀+d*u₀) :
    k=c/u₀+d/v₀ := by
  apply mul_right_cancel₀ v
  apply mul_right_cancel₀ u
  calc
    _=k*u₀*v₀:=by ring
    _=c*v₀+d*u₀:=g
    _=_:=by field_simp

lemma directed (u : u₀≠0) (v : v₀≠0) (g : signed c d k u₀ (v₀^2)=0) :
    ∃ y:ℝ, y≠0 ∧ v₀^2=y^2 ∧ k=c/u₀+d/y := by
  unfold signed at g
  have q:=sub_eq_zero.mp g
  rw [←mul_pow,←mul_pow] at q
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with q|q
  · exact ⟨v₀,v,rfl,unsquare u v (by linear_combination q)⟩
  exact ⟨-v₀,neg_ne_zero.mpr v,(neg_sq _).symm,
    unsquare u (neg_ne_zero.mpr v) (by linear_combination -q)⟩

lemma both (u : u₀≠0) (v : v₀≠0) (g : paired c d k (u₀^2) (v₀^2)=0) :
    ∃ x y:ℝ, x≠0 ∧ y≠0 ∧ u₀^2=x^2 ∧ v₀^2=y^2 ∧ k=c/x+d/y := by
  have q:((k*u₀*v₀)^2-(c*v₀)^2-(d*u₀)^2)^2=(2*c*v₀*d*u₀)^2:=by
    unfold paired at g
    linear_combination g
  have nu:=neg_ne_zero.mpr u
  have nv:=neg_ne_zero.mpr v
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with q|q
  · have t : (k*u₀*v₀)^2=(c*v₀+d*u₀)^2:=by linear_combination q
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with t|t
    · exact ⟨u₀,v₀,u,v,rfl,rfl,unsquare u v t⟩
    exact ⟨-u₀,-v₀,nu,nv,(neg_sq _).symm,(neg_sq _).symm,
      unsquare nu nv (by linear_combination t)⟩
  have t : (k*u₀*v₀)^2=(c*v₀-d*u₀)^2:=by linear_combination q
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with t|t
  · exact ⟨u₀,-v₀,u,nv,rfl,(neg_sq _).symm,
      unsquare u nv (by linear_combination -t)⟩
  exact ⟨-u₀,v₀,nu,v,(neg_sq _).symm,rfl,
    unsquare nu v (by linear_combination -t)⟩

end
end Three.PhaseRoots
