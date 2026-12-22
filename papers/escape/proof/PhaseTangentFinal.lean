import PhaseTangentTorque

/-! A position-valued velocity pair cannot obey both accelerations under its own derivative. -/
namespace Three.PhaseTangent
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic PhaseCircle
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}
  {I z a r p q U V : E}


theorem forbidden (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r : β/α=c e) (f : ∀ a,F (c a)=0)
    (l : Law D) (k : ∀ a,F a=0 → D a=0)
    (a : D x=U) (b : D y=V) (s : D U=F u) (w : D V=F v)
    (g : U∈base F x y) (h : V∈base F x y) : False := by
  have j:=moving m t p r f l a b s w
  have z : Orbit D x y U V d α β γ P Q :=
    ⟨l,m.nx,m.ny,m.nd,k _ m.ax,k _ m.bx,k _ m.gx,k _ m.px,k _ m.qx,m.dist,a,b,
      s.trans m.first,w.trans m.second⟩
  have e₀:=m.unit
  rw [r] at e₀
  obtain ⟨W,n,q,b₁,b₂,d⟩:=(TurnRadial.changing z m.a p r e₀
    (fun y=>k _ (f y)) t j).2
  have i : Vertical F x y W:=⟨n,fun y l=>q _ (k y l),b₁,b₂⟩
  exact d.elim (fun v=>v (g W i)) (fun v=>v (h W i))

end
end Three.PhaseTangent
