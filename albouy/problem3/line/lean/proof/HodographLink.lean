import HodographInverse

/-! A rational specialization of the bearing and the velocity. -/
namespace Three.Hodograph
noncomputable section
open RealPhase RealPhase.Data RealPhase.Fibre Umbilic Place
variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E}
  {N U H n v : V E} {R k s : E}


variable {F : Type} [Field F] {f : ℝ →+* F} {n' v' H' : V F} {s' k' : F}
  {l : Place.Link c f}

lemma link_cross (p : l.vec n n') (q : l.vec v v') :
    l.vec (n ×₃ v) (n' ×₃ v') := by
  intro i
  fin_cases i
  · exact l.sub (l.times (p 1) (q 2)) (l.times (p 2) (q 1))
  · exact l.sub (l.times (p 2) (q 0)) (l.times (p 0) (q 2))
  exact l.sub (l.times (p 0) (q 1)) (l.times (p 1) (q 0))

lemma link_resolvent (d : l.rel k k') (r : l.rel s s') (p : l.vec H H')
    (m : l.vec n n') : l.vec (resolvent k s H n) (resolvent k' s' H' n') :=
  l.sum (l.scale d m) (l.scale r (link_cross m p))

lemma weighted {a : E} {b : F} (g : l.rel a b) (h : b≠0)
    (w : l.vec (a • n) (b • n')) : l.vec n n' := by
  have r := l.scale (l.inverse g h) w
  rw [inv_smul_smul₀ (l.nz g h),inv_smul_smul₀ h] at r
  exact r

lemma read_normal (a : Motion D k R N U H) (b : Anchor D k N U H n v)
    (y : U-v=s • (N+n)) (d : l.rel k k') (r : l.rel s 0) (p : l.vec H H')
    (m : l.vec n n') (e : k'≠0) : l.vec N n' := by
  have w := link_resolvent d r p (link_resolvent d r p m)
  rw [←b.solve a y,evaluate,evaluate,smul_smul,←sq] at w
  have g := l.plus (l.times d d) (l.times (l.times r r) (l.dot p p))
  rw [zero_mul,zero_mul,add_zero,←sq,←sq,←sq] at g
  exact weighted g (pow_ne_zero _ e) w

end
end Three.Hodograph
