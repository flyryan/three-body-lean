import SpaceLiftPlace

/-! All thirteen values, taken on one common finite extension. -/
namespace Three.SpaceLift
noncomputable section
open Three RatioLocal SpaceRows Polynomial LineValue SpaceMap
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {F : Type} [Field F] {P : LineValue.Point K F}
  {i₀ : F →+* E} {a₀ b₀ : K} {C : SpaceRows.Row E}

structure Table (P : LineValue.Point K F) (R : SpaceRows.Row F) : Prop where
  α : Value P R.α 0
  β : Value P R.β 3
  γ : Value P R.γ (-1)
  θ : Value P R.θ 0
  K : Value P R.K (-1)
  L : Value P R.L (-1)
  p₂ : Value P R.p₂ 12
  p₁ : Value P R.p₁ 0
  p₀ : Value P R.p₀ (-12)
  q₁ : Value P R.q₁ (-6)
  q₀ : Value P R.q₀ (-54)
  t₁ : Value P R.t₁ (-2)
  t₀ : Value P R.t₀ 12

lemma Link.table (g : Link G P i₀) (q : SpaceRows.Chart G C) :
    ∃ R : SpaceRows.Row F, transport i₀ R=C ∧ Table P R := by
  obtain ⟨u0,e0,b0⟩:=g.read (a₀:=0) (x:=C.α)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.α)
  obtain ⟨u1,e1,b1⟩:=g.read (a₀:=3) (x:=C.β)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.β)
  obtain ⟨u2,e2,b2⟩:=g.read (a₀:=(-1)) (x:=C.γ)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.γ)
  obtain ⟨u3,e3,b3⟩:=g.read (a₀:=0) (x:=C.θ)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.θ)
  obtain ⟨u4,e4,b4⟩:=g.read (a₀:=(-1)) (x:=C.K)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.K)
  obtain ⟨u5,e5,b5⟩:=g.read (a₀:=(-1)) (x:=C.L)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.L)
  obtain ⟨u6,e6,b6⟩:=g.read (a₀:=12) (x:=C.p₂)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.p₂)
  obtain ⟨u7,e7,b7⟩:=g.read (a₀:=0) (x:=C.p₁)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.p₁)
  obtain ⟨u8,e8,b8⟩:=g.read (a₀:=(-12)) (x:=C.p₀)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.p₀)
  obtain ⟨u9,e9,b9⟩:=g.read (a₀:=(-6)) (x:=C.q₁)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.q₁)
  obtain ⟨u10,e10,b10⟩:=g.read (a₀:=(-54)) (x:=C.q₀)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.q₀)
  obtain ⟨u11,e11,b11⟩:=g.read (a₀:=(-2)) (x:=C.t₁)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.t₁)
  obtain ⟨u12,e12,b12⟩:=g.read (a₀:=12) (x:=C.t₀)
    (by simpa only [map_zero,map_one,map_neg,map_ofNat] using q.t₀)
  refine ⟨⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12⟩,?_,⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩⟩
  simp only [transport,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12]

end
end Three.SpaceLift
