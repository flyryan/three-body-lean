import TurnRadialScale

/-! Independence of both positions and a velocity over the constant field, at all energies. -/
namespace Three.TurnRadial
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape 
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}


theorem independent {K : Type*} [Field K] {i : K →+* E}
    (m : TurnShape.State F x y u v d α β γ P Q) (t : TurnAway.Axis P Q)
    (p : 0<e) (r : β/α=c e) (f : ∀ a,F (c a)=0) (g : ∀ a,F (i a)=0) :
    LineChart.Free i x y := by
  obtain ⟨W,l,k,a,b⟩:=dilation m t p r f
  refine ⟨_,W,(l.scale v).minus (m.law.scale y),l,
    fun t=>?_,fun t=>k _ (g t),?_,?_,?_⟩
  · rw [k _ (g t),g,mul_zero,mul_zero,sub_zero]
  · rw [a,m.left,mul_comm v]
    exact m.moving
  · rw [b,m.right,mul_comm v,sub_self]
  rw [b]
  exact m.ny

theorem changing (m : Orbit F x y u v d α β γ P Q)
    (na : α≠0) (p : 0<e) (r : β/α=c e) (g : c e*(γ-1)=8) (f : ∀ a,F (c a)=0)
    (t : TurnAway.Axis P Q) (j : area x y u v≠0) :
    LineChart.Free (LineFlex.constants m.law).subtype x y ∧ LineFlex.Flex F x y u v := by
  obtain ⟨ns,ng,_⟩:=TurnGalois.bounds c p g
  have n : β≠0:=by
    rintro rfl
    rw [zero_div] at r
    exact (map_ne_zero c).mpr p.ne' r.symm
  have h : TurnShape.State F x y u v d α β γ P Q:=⟨m,na,ng,by rw [r,g],j⟩
  refine ⟨independent h t p r f (fun a=>a.property),?_⟩
  have ax : P=0 ∨ Q=0:=by rcases t with ⟨_,a⟩|⟨a,_⟩;exact .inr a;exact .inl a
  have ac : P≠0 ∨ Q≠0:=by rcases t with ⟨a,_⟩|⟨_,a⟩;exact .inl a;exact .inr a
  exact TurnBase.changing m na n ng ns ax ac j (dilation h t p r f)

end
end Three.TurnRadial
