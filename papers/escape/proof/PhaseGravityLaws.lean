import PhaseScaleFinal

/-! The coefficients of the two axes give the normalized force constants. -/
namespace Three.PhaseGravity
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis IsoPair PhaseScale
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {G m M : ℝ} [LinearOrder E] [IsStrictOrderedRing E]


variable (p : Pair c G m M F X Y U V₀ x d)
include p

omit [CharZero E] [IsStrictOrderedRing E] in
theorem gravity_ratio : c (8*M*G)/c (2*m*G)=c (IsoPair.ratio m M) := by
  rw [←map_div₀,IsoPair.ratio]
  congr 1
  field_simp [p.twin.ne',p.gravity.ne']
  ring

omit [CharZero E] [IsStrictOrderedRing E] in
theorem units : c (IsoPair.ratio m M)*(c (shape m M)-1)=8 := by
  have g : IsoPair.ratio m M*(shape m M-1)=8 := by
    unfold IsoPair.ratio shape
    field_simp [p.twin.ne',p.apex.ne']
    ring
  simpa only [map_mul,map_sub,map_one,map_ofNat] using congrArg c g

omit [CharZero E] in
theorem negative : IsoPair.along c G m M x d≠0 ∧ IsoPair.across c G m M d≠0 := by
  have a:=Jacobi.positive c p.gravity
  have b:=Jacobi.positive c p.twin
  have t:=Jacobi.positive c p.apex
  have i:=p.nx
  have j:=p.nd
  unfold IsoPair.along IsoPair.across
  exact ⟨neg_ne_zero.mpr (by positivity),div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (by positivity)) a.ne') (pow_ne_zero 3 j.ne')⟩

end
end Three.PhaseGravity
