import PhaseGravityOrbit

/-! A velocity variation for the physical isosceles pair with one rotating vector. -/
namespace Three.PhaseGravity
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis IsoPair PhaseScale
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {G m M : ℝ} [LinearOrder E] [IsStrictOrderedRing E]


theorem variation (roots : Umbilic.Roots E)
    (p : Pair c G m M F X Y U V₀ x d) :
    PhaseCancel.Moves F X Y U V₀ := by
  obtain ⟨k,y,n,f,t,b⟩:=p.normalize roots
  have o:=orbit p t b
  have z:=p.turn n
  have q:=gravity_ratio p
  have a : c (2*m*G)≠0:=(map_ne_zero_iff _ c.injective).mpr
    (mul_pos (mul_pos zero_lt_two p.twin) p.gravity).ne'
  have r : 0<IsoPair.ratio m M:=div_pos (mul_pos (by norm_num) p.apex) p.twin
  have e : c (8*M*G)/c (2*m*G)*(c (shape m M)-1)=8:=by rw [q,units p]
  have w:=negative p
  have s:=PhaseShape.changing o z (fun h=>by
    rw [p.base.acceleration,h,zero_div,add_zero]
    exact mul_ne_zero w.1 p.nx.ne') (fun h=>by
    rw [b.acceleration,h,zero_div,add_zero]
    exact mul_ne_zero w.2 b.nx)
  exact unscale n f (PhaseCancel.variation roots
    ⟨o,a,p.shape_pos.ne',e,s⟩ z r q p.fixed p.base b (p.still k))

end
end Three.PhaseGravity
