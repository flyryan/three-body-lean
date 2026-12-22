import PhaseCancelAxis

/-! At fixed Cartesian positions at least one component of velocity has an algebraic variation. -/
namespace Three.PhaseCancel
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis PhaseView
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {w w' : E}


theorem moves (a : Axis F X U x u s) (b : Axis F Y V₀ y v r)
    (l : Law W) (k : ∀ t,F t=0 → W t=0)
    (x₁ : W x=0) (y₁ : W y=0) (h : W u≠0 ∨ W v≠0)
    (z : W ∘ X=0) (w : W ∘ Y=0) : Moves F X Y U V₀ :=
  ⟨W,l,k,z,w,h.imp (fun p t=>p (a.hold l x₁ z t)) (fun p t=>p (b.hold l y₁ w t))⟩

theorem variation [LinearOrder E] [IsStrictOrderedRing E]
    (roots : Umbilic.Roots E)
    (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r₀ : β/α=c e) (f : ∀ a,F (c a)=0)
    (a : Axis F X U x u s) (b : Axis F Y V₀ y v r)
    (st : X ×₃ U=0 ∨ Y ×₃ V₀=0) : Moves F X Y U V₀ := by
  have q:=m.unit
  rw [r₀] at q
  obtain ⟨W,l,k,m₁,m₂,h⟩:=(TurnRadial.changing m.toOrbit m.a p r₀ q f t m.moving).2
  by_cases g : X ×₃ U=0
  · by_cases z : Y ×₃ V₀=0
    · exact moves a b l k m₁ m₂ h (a.still g l k m₁) (b.still z l k m₂)
    obtain ⟨L,w,d,k₁,k₂,e₁,e₂,v⟩:=fix roots m t p r₀ f b z (.inr rfl) l k m₁ m₂
    exact moves a b w d k₁ k₂ (by rw [e₁,e₂];exact h) (a.still g w d k₁) v
  obtain ⟨L,w,d,k₁,k₂,e₁,e₂,v⟩:=fix roots m t p r₀ f a g (.inl rfl) l k m₁ m₂
  exact moves a b w d k₁ k₂ (by rw [e₁,e₂];exact h) v (b.still (st.resolve_left g) w d k₂)

end
end Three.PhaseCancel
