import LineFramesLocked

/-! Construct the same locked Newtonian pair for either consequence. -/
namespace Three.LineFrames
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex LineOrder LineOrdered ComplexConjugate
variable {E L : Type} [Field E] [Field L] {ι : ℝ →+* E} {e : E →+* L}
  {j : ℂ →+* L} {a w : ℂ} {p q r M h : ℝ} {x y u v : E} {F : E → E} {D W : L → L}


open LineBalance

def Compatible (α β γ : ℝ) :=
  ∃ t : ℝ, Root α β γ t ∧ LineJoint.Both α β γ t ∧ ¬Separate α β γ t

theorem lifted [LinearOrder E] [IsStrictOrderedRing E]
    (d : LineReal.System ι x y u v F h a w p q r) (b : Metric a w p q r M)
    (i : LineNormals.independent a w) (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (k : x*v-y*u≠0) (no : ¬Flex F x y u v) :
    ∃ (τ : ℝ →+* AlgebraicClosure E) (D : AlgebraicClosure E → AlgebraicClosure E)
       (X Y U V : AlgebraicClosure E),
      LineOrdered.Pair τ D X Y U V (p*r/M) (p*q/M) (q*r/M) ∧
      LineJoint.Locked D X Y := by
  let e := algebraMap E (AlgebraicClosure E)
  obtain ⟨j,c⟩ := lift_complex ι e
  obtain ⟨D,l⟩ := c.extension d.law d.fixed
  exact ⟨_,D,_,_,_,_,(physical d b i hp hq hr k).map e l.law l.extends_real,
    locked c l d i hp hq hr (speed k) k no⟩

end
end Three.LineFrames
