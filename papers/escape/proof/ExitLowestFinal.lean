import ExitLowestInvariance

/-! Shift invariance needs only pointwise first variations. -/
namespace Three.ExitLowest
noncomputable section
open Polynomial ExitPartial ExitRank Filter Topology ExitInitial
variable {a b c L Y : Edge → ℝ} {s e t r x : ℝ} {f : MvPolynomial Edge ℝ} {F B : Polynomial Form} {d n : ℕ} {α β : ℝ}


theorem invariant (h : Initial a b c f B d n) (s : ℝ) (L : Edge→ℝ) (α β : ℝ) :
    value (RingHom.id ℝ) s
      (ExitShift.shift (RingHom.id ℝ) L (velocity a b s) (orbit a b c s) α β)
      (B.coeff 0) = value (RingHom.id ℝ) s L (B.coeff 0) := by
  have e:=axis h s L α (β/2)
  rwa [at_zero,mul_div_cancel₀ β (show (2:ℝ)≠0 by norm_num)] at e

def presentation (a b c : Edge→ℝ) (s : ℝ) (L : Edge→ℝ) (f : MvPolynomial Edge ℝ) : Prop :=
  ∃ Y : ℝ→Edge→ℝ, (∀ j,Tendsto (fun t=>Y t j) (𝓝[>] (0:ℝ)) (𝓝 (L j))) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), MvPolynomial.eval (query a b c s (Y t) t) f=0

theorem plane (h : Initial a b c f B d n) (p : presentation a b c s L f) :
    ExitShift.vanishes (RingHom.id ℝ) s L (velocity a b s) (orbit a b c s) (B.coeff 0) := by
  obtain ⟨Y,l,m⟩:=p
  intro α β
  exact (invariant h s L α β).trans (first h l m)

end
end Three.ExitLowest
