import LineFramesLift

/-! A radial variation and the direction of motion are independent for a changing shape. -/
namespace Three.LineFrames
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex LineOrder LineOrdered ComplexConjugate
variable {E L : Type} [Field E] [Field L] {ι : ℝ →+* E} {e : E →+* L}
  {j : ℂ →+* L} {a w : ℂ} {p q r M h : ℝ} {x y u v : E} {F : E → E} {D W : L → L}


lemma free [CharZero L] (l : Lift e j F D)
    (d : LineReal.System ι x y u v F h a w p q r)
    (n : down e j u v / 2≠0) (k : x*v-y*u≠0) (g : Law W)
    (z : ∀ t, D t=0 → W t=0) (hx : W (e x)=e x) (hy : W (e y)=e y) :
    LineChart.Free (constants l.law).subtype (up e j x y) (down e j x y) := by
  have f := z _ (l.fixed Complex.I)
  have upW : W (up e j x y)=up e j x y := by
    rw [up,g.add,prodD g,f,hx,hy,zero_mul,zero_add]
  have downW : W (down e j x y)=down e j x y := by
    rw [down,g.sub,prodD g,f,hx,hy,zero_mul,zero_add]
  apply LineConstants.independent l.law g (fun t => t.property) (fun t => z _ t.property)
  · rw [l.down,d.xdot,d.ydot]
    exact fun b => n (by rw [b,zero_div])
  rw [l.down,l.up,d.xdot,d.ydot,upW,downW]
  intro y₀
  apply mul_ne_zero ((map_ne_zero j).mpr Complex.I_ne_zero) ((map_ne_zero e).mpr k)
  rw [←determinant]
  linear_combination y₀ / 2

end
end Three.LineFrames
