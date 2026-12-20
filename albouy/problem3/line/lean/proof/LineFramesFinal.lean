import LineFramesLifted

/-! Two independent consequences of a nonzero wedge for the same pair. -/
namespace Three.LineFrames
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex LineOrder LineOrdered ComplexConjugate
variable {E L : Type} [Field E] [Field L] {ι : ℝ →+* E} {e : E →+* L}
  {j : ℂ →+* L} {a w : ℂ} {p q r M h : ℝ} {x y u v : E} {F : E → E} {D W : L → L}


variable [LinearOrder E] [IsStrictOrderedRing E]

theorem test (d : LineReal.System ι x y u v F h a w p q r)
    (b : Metric a w p q r M) (i : LineNormals.independent a w)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (k : x*v-y*u≠0) (no : ¬Flex F x y u v) :
    Compatible (p*r/M) (p*q/M) (q*r/M) := by
  obtain ⟨_,_,_,_,_,_,z,l⟩ := lifted d b i hp hq hr k no
  exact LineJoint.test z.dyn z.moving l z.left z.middle z.right

theorem change (d : LineReal.System ι x y u v F h a w p q r)
    (b : Metric a w p q r M) (i : LineNormals.independent a w)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (k : x*v-y*u≠0) : Flex F x y u v := by
  by_contra no
  obtain ⟨_,_,_,_,_,_,z,l⟩ := lifted d b i hp hq hr k no
  exact l (LineGaps.radial z.dyn z.moving z.left z.middle z.right)

end
end Three.LineFrames
