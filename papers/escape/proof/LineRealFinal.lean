import LineRealLift

/-! Exact derivation of the complex pole equations from the real accelerations -/
namespace Three.LineReal
noncomputable section
open ZPlane LineChart LineKinetic LineConstants LineNormals ComplexConjugate
variable {E L : Type*} [Field E] [Field L] {c : ℝ →+* E} {e : E →+* L} {j : ℂ →+* L} {a w : ℂ} {h r s t : ℝ} {x y u v : E} {F : E → E} {D : L → L}


lemma add_up (e : E →+* L) (j : ℂ →+* L) (x y u v : E) :
    up e j (x+u) (y+v) = up e j x y + up e j u v := by
  simp only [up,map_add]
  ring
lemma add_down (e : E →+* L) (j : ℂ →+* L) (x y u v : E) :
    down e j (x+u) (y+v) = down e j x y + down e j u v := by
  simp only [down,map_add]
  ring

theorem laws [CharZero L] (b : Place c e j) (d : System c x y u v F h a w r s t)
    (k : LineNormals.independent a w) (m : Lift e j F D) :
    Laws j (up e j x y) (down e j x y) (up e j u v/2) (down e j u v/2)
      D ((h:ℂ)/2) (ray a r) (ray w s) (ray (a+w) t) := by
  have l := (b.values k.left d.nz.1 r).2
  have o := (b.values k.flip.left d.nz.2.1 s).2
  have z := (b.values k.last.left d.nz.2.2 t).2
  refine ⟨m.law,m.fixed,?_,?_,b.energy d k,?_,?_⟩
  · rw [m.up,d.xdot,d.ydot]
    ring
  · rw [m.down,d.xdot,d.ydot]
    ring
  · rw [half m.law,m.up,d.udot,d.vdot,add_up,add_up,←l.1,←o.1,←z.1]
    ring
  rw [half m.law,m.down,d.udot,d.vdot,add_down,add_down,←l.2,←o.2,←z.2]
  ring

end
end Three.LineReal
