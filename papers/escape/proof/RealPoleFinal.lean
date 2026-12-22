import RealPoleFinite

/-! Every residue of a late real algebraic primitive must vanish. -/
namespace Three.RealPole
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitLift LineAdjoin Locked Filter Topology 
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {s t x y : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {k : ℝ →+* K} {a b c h u v w : ℝ} {f g : ℝ → ℝ} 


theorem Test.zero (y : Test h f a) (p : OpenTest.primitive f) : a=0 := by
  obtain ⟨u,d,P,n,w⟩:=p
  obtain ⟨D,clock,c⟩:=ExitGerm.extend
  obtain ⟨T,l,b⟩:=extend_rule out.injective (clock.law.post out)
  have step : ∀ z,T (out z)=out (D z):=b
  have ck : Clock (out.comp ExitGerm.k) T (out ExitGerm.time) :=
    ⟨l,by rw [step,clock.step,map_one],
       by intro a;rw [RingHom.comp_apply,step,clock.real,map_zero]⟩
  let K := LineFlex.constants l
  have : IsAlgClosed K:=LineGaps.closed l
  let k : ℝ →+* K:=(out.comp ExitGerm.k).codRestrict K ck.real
  obtain ⟨_,m⟩:=LinePlaces.variable_map (i:=K.subtype) l ck.step (fun a=>a.property)
  have alg := OpenEmbed.algebraic (k:=k) m ((OpenEmbed.germ n w).map out)
  refine finite (k:=k) m ck.step l (fun a=>a.property) alg (RingHom.id Ambient)
    rfl (fun _=>rfl) ?_ y
  rw [RingHom.id_apply,step,c (show ExitGerm.along u f from d)]

end
end Three.RealPole
