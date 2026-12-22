import LineJointField

/-! Physical adjacent gap equations force the global and local test on one and the same system. -/
namespace Three.LineJoint
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage LineMean
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {a b c t : ℝ} {k : ℝ →+* K} {s x A B : E} {D : E → E}
  {i : K →+* E} {j : FieldOf K →+* E} {F X Y : Fin (n+1) → E}


def Locked (D : E → E) (x y : E) : Prop :=
  ¬ ∃ U, Law U ∧ (∀ z, D z=0 → U z=0) ∧ U x=x ∧ U y=y

variable {k₀ : ℝ →+* E} {y u v : E}

theorem motion [IsAlgClosed E] (m : LineGaps.Motion k₀ D x y u v a b c)
    (g : x*v-y*u≠0) (p : Locked D x y) (w : Root a b c t) : Both a b c t := by
  let R := LineFlex.constants m.law
  let _ : IsAlgClosed R := LineGaps.closed m.law
  let k' : ℝ →+* R := k₀.codRestrict R m.fixed
  let T := LineGaps.shapeD D x (x*v-y*u)
  have l : Law T := m.law.scale _
  have d : T (y/x)=1 := LineGaps.step m g
  have f (z : R) : T (R.subtype z)=0 := by
    have e : D (R.subtype z)=0 := z.property
    unfold T
    rw [LineGaps.shapeD,e,mul_zero]
  obtain ⟨j,h⟩ := LinePlaces.variable_map l d f
  refine required (k:=k') h l d f (LineGaps.system m rfl g) ?_ w
  by_contra e
  obtain ⟨W,r,z,v'⟩ := LineKinetic.vary e
  have b : W (y/x)=0 := z ⟨_,⟨_,h.var⟩⟩
  have a (u : R) : W (R.subtype u)=0 := z ⟨_,⟨_,h.base u⟩⟩
  apply p
  refine ⟨_,r.scale x,fun u k => by rw [show W u=0 from a ⟨u,k⟩,mul_zero],
    by rw [v',mul_one],?_⟩
  have r' := prodD r (y/x) x
  rw [div_mul_cancel₀ _ m.nz,b,zero_mul,zero_add,v',mul_one] at r'
  rw [r',mul_div_cancel₀ _ m.nz]

theorem test [IsAlgClosed E] (m : LineGaps.Motion k₀ D x y u v a b c)
    (g : x*v-y*u≠0) (p : Locked D x y) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ∃ t : ℝ, Root a b c t ∧ Both a b c t ∧ ¬Separate a b c t := by
  obtain ⟨t,o⟩ := LineCentral.exists_positive ha hb hc
  have h := motion m g p o
  refine ⟨t,o,h,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,y,z⟩ := h
  exact fun e => LineBalance.reject e z y

end
end Three.LineJoint
