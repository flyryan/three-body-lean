import PhaseScaleHeight

/-! The constant scaling retains precisely the same choice of rotating axis. -/
namespace Three.PhaseScale
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis IsoPair
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {G m M : ℝ} [LinearOrder E] [IsStrictOrderedRing E]


variable (p : Pair c G m M F X Y U V₀ x d)
include p

omit [CharZero E] [IsStrictOrderedRing E] in
theorem Pair.still (k : E) : X ×₃ U=0 ∨ (k • Y) ×₃ (k • V₀)=0 := by
  rcases p.choice with ⟨_,q⟩|⟨b,_⟩
  · right
    rw [scaled_cross,cross_scaled,q,smul_zero,smul_zero]
  exact .inl b

omit [CharZero E] in
theorem Pair.turn (n : k≠0) :
    TurnAway.Axis (spin X U) (spin (k • Y) (k • V₀)) := by
  unfold spin
  rw [scaled_cross,cross_scaled]
  rcases p.choice with ⟨b,q⟩|⟨b,q⟩
  · exact .inl ⟨(Umbilic.pos b).ne',by rw [q,smul_zero,smul_zero,dot_zero]⟩
  exact .inr ⟨by rw [b,dot_zero],(Umbilic.pos (smul_ne_zero n (smul_ne_zero n q))).ne'⟩

end
end Three.PhaseScale
