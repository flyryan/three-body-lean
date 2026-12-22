import ExitReadForm

/-! A pointwise family of zeros is incompatible with a transverse derivation. -/
namespace Three.ExitRead
noncomputable section
open Filter Topology Set ExitLift ExitGerm ExitRank ExitPartial ExitInitial ExitLowest 
variable {Z U V : ℝ → Edge → ℝ} {a b c : Edge → ℝ} {s t : ℝ} {f : MvPolynomial Edge ℝ}


theorem forces {D : E → E} (l : Clock k D time)
    (p : ∃ W,ExitRate.variation D time W ∧
      ExitPlane.vol (tangent k time a b) (curve k time a b c) (W ∘ image Z) ≠ 0)
    (q : ∀ᶠ s in atTop,presentation a b c s (Z s) f) : f=0 := by
  by_contra u
  obtain ⟨B,d,n,h⟩:=extract a b c u
  apply h.live
  apply ExitShift.conic l p
  intro x y
  rw [on_plane,transfer]
  apply equals (g:=0)
  exact q.mono fun _ e=>plane h e x y

end
end Three.ExitRead
