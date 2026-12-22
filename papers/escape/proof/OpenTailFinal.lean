import OpenTailTwo

/-! An algebraic primitive on a late real interval forces all four coefficients to vanish. -/
namespace Three.OpenTail
noncomputable section
open Filter Topology ExitPulse ExitLift ExitAlphabet ExitGerm OpenMasks
variable {r : ℝ → Edge → ℝ} {a b : Edge → ℝ} {p : Expr} {f : ℝ → ℝ}


theorem obstruction (o : a .x ≠ a .y) (q : pair a b r)
    (u : ∀ᶠ s in atTop,f s=run (RingHom.id ℝ) s (read r a s) a p)
    (h : OpenTest.primitive f) :
    vanishes p := by
  obtain ⟨y,d,P,n,w⟩:=h
  obtain ⟨D,clock,c⟩:=ExitGerm.extend
  refine OpenField.detects clock (fields q) o (agree o) ?_ (OpenEmbed.germ n w)
  rw [c (show ExitGerm.along y f from d),restore,ExitAlong.reading]
  exact ExitGerm.equals u

theorem radial (o : a .x ≠ a .y) (q : pair a b r)
    (l : ∀ᶠ s in atTop,r s .z=s+a .z)
    (u : ∀ᶠ s in atTop,f s=run (RingHom.id ℝ) s (r s) a p)
    (h : OpenTest.primitive f) :
    vanishes p := by
  refine obstruction o q ?_ h
  filter_upwards [l,u] with s e w
  have d : read r a s = r s := by
    funext i
    cases i
    · rfl
    · rfl
    · exact e.symm
  rw [d,w]

end
end Three.OpenTail
