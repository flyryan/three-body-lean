import ExitReadResponse

/-! First variations along the scalene reference flight exclude every polynomial. -/
namespace Three.ExitRead
noncomputable section
open Filter Topology Set ExitLift ExitGerm ExitRank ExitPartial ExitInitial ExitLowest 
variable {Z U V : ℝ → Edge → ℝ} {a b c : Edge → ℝ} {s t : ℝ} {f : MvPolynomial Edge ℝ}
  {m : RealPhase.Data} {v q w : RealPhase.Point} {δ g : ℝ} {D : E → E}


open ExitPlane ImpulseSieve

theorem independent (h : Scalene v) (d : δ≠0) (n : g≠0)
    (p : tracking m v v (offset m v δ) g U)
    (q : tracking m v (offset m v δ) (offset m v δ) g V)
    (z : ∀ᶠ s in atTop,presentation (speed v) (ExitPlane.slope v (offset m v δ))
      (speed (offset m v δ)) s (impact s (U s) (V s)) f) : f=0 := by
  obtain ⟨D,l,y⟩:=ExitGerm.extend
  have r:=ExitRank.rank l h d n (roots h m d) (transport y h d p) (transport y h d q)
  rw [sum] at r
  exact forces l r z

end
end Three.ExitRead
