import LineFramesFree

/-! Absence of a velocity variation implies the scale obstruction in the lifted coordinates. -/
namespace Three.LineFrames
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex LineOrder LineOrdered ComplexConjugate
variable {E L : Type} [Field E] [Field L] {ι : ℝ →+* E} {e : E →+* L}
  {j : ℂ →+* L} {a w : ℂ} {p q r M h : ℝ} {x y u v : E} {F : E → E} {D W : L → L}


theorem locked [CharZero L] (b : Place ι e j) (l : Lift e j F D)
    (d : LineReal.System ι x y u v F h a w p q r)
    (i : LineNormals.independent a w) (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (n : u^2+v^2≠0) (k : x*v-y*u≠0) (no : ¬Flex F x y u v) :
    LineJoint.Locked D (e (gap ι x y a)) (e (gap ι x y w)) := by
  rintro ⟨W,g,z,f,t⟩
  have e₀ (r : ℝ) : W (e (ι r))=0 := z _ (by rw [l.extends_real,d.fixed,map_zero])
  obtain ⟨hx,hy⟩ := from_gaps i g e₀ f t
  obtain ⟨A,B⟩ := speeds e j n
  have m : LineConstants.Motion (inner l) (constants l.law).subtype
      (up e j x y) (down e j x y) (up e j u v/2) (down e j u v/2)
      D ((h:ℂ)/2) a w p q r := ⟨LineReal.laws b d i l,fun x => x.property⟩
  exact no (LineFlex.restrict l B (LineConstants.varies
    (free l d B k g z hx hy) m i hp hq hr A B))

theorem speed [LinearOrder E] [IsStrictOrderedRing E] (k : x*v-y*u≠0) : u^2+v^2≠0 := by
  intro t
  have a : u=0 := by nlinarith only [t,sq_nonneg v]
  have b : v=0 := by nlinarith only [t,sq_nonneg u]
  exact k (by rw [a,b,mul_zero,mul_zero,sub_zero])

end
end Three.LineFrames
