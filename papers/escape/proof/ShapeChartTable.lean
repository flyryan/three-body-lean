import ShapeChartSlope

/-! All thirteen entries are read together after adjoining finitely many radicals. -/
namespace Three.ShapeChart
noncomputable section
open Three RatioLocal SpacePlace SpaceRows SpaceJet ShapeRoot
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E} {α τ : Base V}


open ShapeField LineValue LineChart LinePolynomial LineAdjoin SpaceLift SpaceMap
variable {j : FieldOf (LineFlex.constants G.law) →+* E}

lemma specialise [CharZero E] [IsAlgClosed E] (m : Param (LineFlex.constants G.law).subtype s j)
    (q : Data G C) :
    Later (fun S : IntermediateField j.fieldRange E=>
      ∀ P : LineValue.Point (LineFlex.constants G.law) S,
        Link G P (embedding S) → LineTame.Full P →
        ∃ R : SpaceRows.Row S, SpaceMap.transport (embedding S) R=C ∧ SpaceLift.Table P R) := by
  have z:=((ShapeField.finite m q.α).and
    ((ShapeField.finite m q.β).and
    ((ShapeField.finite m q.γ).and
    ((ShapeField.finite m q.θ).and
    ((ShapeField.finite m q.K).and
    ((ShapeField.finite m q.L).and
    ((ShapeField.finite m q.p₂).and
    ((ShapeField.finite m q.p₁).and
    ((ShapeField.finite m q.p₀).and
    ((ShapeField.finite m q.q₁).and
    ((ShapeField.finite m q.q₀).and
    ((ShapeField.finite m q.t₁).and
    (ShapeField.finite m q.t₀)))))))))))))
  apply z.imp
  rintro S ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ P l f
  have read {x : E} {c : LineFlex.constants G.law}
      (t : Seen G j x (embedding S (P.i c)) S) : Lift (embedding S) P x c := by
    obtain ⟨b,k,y⟩:=t P l f
    rw [P.i.injective ((embedding S).injective k)] at y
    exact y
  obtain ⟨u0,e0,b0⟩:=read (c:=(0)) (x:=C.α)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r0)
  obtain ⟨u1,e1,b1⟩:=read (c:=(3)) (x:=C.β)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r1)
  obtain ⟨u2,e2,b2⟩:=read (c:=(-1)) (x:=C.γ)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r2)
  obtain ⟨u3,e3,b3⟩:=read (c:=(0)) (x:=C.θ)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r3)
  obtain ⟨u4,e4,b4⟩:=read (c:=(-1)) (x:=C.K)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r4)
  obtain ⟨u5,e5,b5⟩:=read (c:=(-1)) (x:=C.L)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r5)
  obtain ⟨u6,e6,b6⟩:=read (c:=(12)) (x:=C.p₂)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r6)
  obtain ⟨u7,e7,b7⟩:=read (c:=(0)) (x:=C.p₁)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r7)
  obtain ⟨u8,e8,b8⟩:=read (c:=(-12)) (x:=C.p₀)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r8)
  obtain ⟨u9,e9,b9⟩:=read (c:=(-6)) (x:=C.q₁)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r9)
  obtain ⟨u10,e10,b10⟩:=read (c:=(-54)) (x:=C.q₀)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r10)
  obtain ⟨u11,e11,b11⟩:=read (c:=(-2)) (x:=C.t₁)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r11)
  obtain ⟨u12,e12,b12⟩:=read (c:=(12)) (x:=C.t₀)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using r12)
  refine ⟨⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12⟩,?_,⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩⟩
  simp only [SpaceMap.transport,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12]

end
end Three.ShapeChart
