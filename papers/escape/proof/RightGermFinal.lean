import RightGermLift

/-! All thirteen coefficients descend to the same valued field. -/
namespace Three.RightGerm
noncomputable section
open Three RatioLocal LineValue SpaceRows SpaceMap RightNear RightFit SpaceLift
variable {E F K : Type} [Field E] [Field F] [Field K] {P : LineValue.Point K F}
  {s x y r w a b c d e k h p q : E} {D H : E → E} {G : Clock D s} {X : Row E}
  {t z f g u v : F} {Y : Row F} {A B α β : K} {ι : F →+* E} {L : F → F}


structure Table (P : LineValue.Point K F) (t : F) (Y : SpaceRows.Row F) (A B : K) : Prop where
  α : Germ P t Y.α (-2)
  β : Germ P t Y.β (-1)
  γ : Germ P t Y.γ 1
  θ : Germ P t Y.θ (-2)
  K : Germ P t Y.K (-1)
  L : Germ P t Y.L (-1)
  p₂ : Germ P t Y.p₂ (2*(A+6))
  p₁ : Germ P t Y.p₁ (-(A+6))
  p₀ : Germ P t Y.p₀ (87-38*A)
  q₁ : Germ P t Y.q₁ (-(A+6))
  q₀ : Germ P t Y.q₀ (39-16*A)
  t₁ : Germ P t Y.t₁ (3*A+B-2)
  t₀ : Germ P t Y.t₀ (-2*A+4*B-17)

theorem join_rows (l : Link G P ι)
    (q : Fit G ((ι t)^2) X (RightPlus.positive (ι (P.i A)) (ι (P.i B)))) :
    ∃ Y, transport ι Y=X ∧ Table P t Y A B := by
  obtain ⟨u0,e0,b0⟩:=lift l (A:=(-2)) (x:=X.α) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.α)
  obtain ⟨u1,e1,b1⟩:=lift l (A:=(-1)) (x:=X.β) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.β)
  obtain ⟨u2,e2,b2⟩:=lift l (A:=1) (x:=X.γ) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.γ)
  obtain ⟨u3,e3,b3⟩:=lift l (A:=(-2)) (x:=X.θ) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.θ)
  obtain ⟨u4,e4,b4⟩:=lift l (A:=(-1)) (x:=X.K) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.K)
  obtain ⟨u5,e5,b5⟩:=lift l (A:=(-1)) (x:=X.L) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.L)
  obtain ⟨u6,e6,b6⟩:=lift l (A:=(2*(A+6))) (x:=X.p₂) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.p₂)
  obtain ⟨u7,e7,b7⟩:=lift l (A:=(-(A+6))) (x:=X.p₁) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.p₁)
  obtain ⟨u8,e8,b8⟩:=lift l (A:=(87-38*A)) (x:=X.p₀) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.p₀)
  obtain ⟨u9,e9,b9⟩:=lift l (A:=(-(A+6))) (x:=X.q₁) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.q₁)
  obtain ⟨u10,e10,b10⟩:=lift l (A:=(39-16*A)) (x:=X.q₀) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.q₀)
  obtain ⟨u11,e11,b11⟩:=lift l (A:=(3*A+B-2)) (x:=X.t₁) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.t₁)
  obtain ⟨u12,e12,b12⟩:=lift l (A:=(-2*A+4*B-17)) (x:=X.t₀) (t:=t)
    (by simpa only [RightPlus.positive,map_zero,map_one,map_neg,map_ofNat,map_mul,map_add,map_sub] using q.t₀)
  refine ⟨⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12⟩,?_,⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩⟩
  simp only [transport,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12]

end
end Three.RightGerm
