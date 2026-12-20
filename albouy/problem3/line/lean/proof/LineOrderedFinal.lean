import LineOrderedForce

/-! The varying-shape hypotheses at any energy after ordering the bodies. -/
namespace Three.LineOrdered
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex LineOrder ComplexConjugate
variable {E : Type} [Field E] {ι : ℝ →+* E} {g : Mix E} {f : Mix ℝ} {σ : Edge → ℝ}
  {i j k : I} {m : Data} {a w : ℂ} {p q r : ℝ}
  {M h : ℝ} {x y u v : E} {D : E → E}


structure Pair (ι : ℝ →+* E) (D : E → E) (X Y U V : E) (α β γ : ℝ) : Prop where
  dyn : LineGaps.Motion ι D X Y U V α β γ
  moving : X*V-Y*U≠0
  left : 0<α
  middle : 0<β
  right : 0<γ

theorem physical (d : LineReal.System ι x y u v D h a w p q r)
    (t : Metric a w p q r M) (i : LineNormals.independent a w)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (k : x*v-y*u≠0) :
    Pair ι D (gap ι x y a) (gap ι x y w) (gap ι u v a) (gap ι u v w)
      (p*r/M) (p*q/M) (q*r/M) :=
  ⟨motion d t,wedge i ι k,div_pos (mul_pos hp hr) t.pos,
    div_pos (mul_pos hp hq) t.pos,div_pos (mul_pos hq hr) t.pos⟩

theorem Pair.map {L : Type} [Field L] {T : L → L} (d : Pair ι D x y u v p q r)
    (e : E →+* L) (l : Law T) (b : ∀ z, T (e z)=e (D z)) :
    Pair (e.comp ι) T (e x) (e y) (e u) (e v) p q r := by
  refine ⟨d.dyn.map e l b,?_,d.left,d.middle,d.right⟩
  rw [←map_mul,←map_mul,←map_sub]
  exact (map_ne_zero e).mpr d.moving

end
end Three.LineOrdered
