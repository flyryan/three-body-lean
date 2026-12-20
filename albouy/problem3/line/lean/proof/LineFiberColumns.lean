import LineFiberRatio

/-! Recover both ordered positions and velocities from the first one. -/
namespace Three.LineFiber
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape LineKepler
variable {E F : Type} [Field E] [Field F] {φ : Phase →+* E} {ψ : Phase →+* F} {c : ℝ →+* F}
  {m : Data} {h t : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {l : Place.Link (scalar φ) c}


lemma columns (w : Ruler.At m h ℓ S φ) (q : Idx → Phase) (P : Point)
    (shape : y P = t • x P) (g : ∀ z∈S, y (observe (relative z) ∘ q) =
      t • x (observe (relative z) ∘ q)) (u : l.vec (φ ∘ x q) (c ∘ x P)) :
    l.vec (φ ∘ q) (c ∘ P) := by
  rintro (i|i)
  · exact u i
  change l.rel (φ (q (.inr i))) (c (y P i))
  rw [second w q g,shape,Pi.smul_apply,smul_eq_mul,map_mul]
  exact l.times (l.const _) (u i)

end
end Three.LineFiber
