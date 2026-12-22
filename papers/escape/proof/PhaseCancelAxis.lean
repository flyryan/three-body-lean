import PhaseCancelCorrection

/-! Cancel the change of the entire rotating vector while retaining both rate variations. -/
namespace Three.PhaseCancel
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis PhaseView
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {w w' : E}


theorem fix [LinearOrder E] [IsStrictOrderedRing E]
    (roots : Umbilic.Roots E)
    (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r₀ : β/α=c e) (f : ∀ a,F (c a)=0)
    (a : Axis F X U w w' s) (g : X ×₃ U≠0) (q : w=x ∨ w=y)
    (l : Law W) (k : ∀ t,F t=0 → W t=0)
    (x₁ : W x=0) (y₁ : W y=0) :
    ∃ L, Law L ∧ (∀ t,F t=0 → L t=0) ∧ L x=0 ∧ L y=0 ∧
      L u=W u ∧ L v=W v ∧ L ∘ X=0 := by
  obtain ⟨i,D,j,h,o,n,b,g₁,g₂,g₃⟩:=direction roots m t p r₀ f a g q
  obtain ⟨L,B,z,u₁,v₁,t₁,t₂,t₃⟩:=adjust l k x₁ y₁ h o n b g₁ g₂ g₃
  have g : L w=0:=q.elim (fun b=>by rw [b,u₁]) (fun b=>by rw [b,v₁])
  exact ⟨L,B,z,u₁,v₁,t₁,t₂,a.fix j B z g t₃⟩

def Moves (F : E → E) (X Y U V₀ : V E) :=
  ∃ L, Law L ∧ (∀ t,F t=0 → L t=0) ∧ L ∘ X=0 ∧ L ∘ Y=0 ∧
    (L ∘ U≠0 ∨ L ∘ V₀≠0)

end
end Three.PhaseCancel
