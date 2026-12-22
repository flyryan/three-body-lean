import LineKeplerImages

/-! Use any real point with the prescribed constants as a reference velocity, including radial states. -/
namespace Three.LineKepler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h t k : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}


lemma Images.anchor (a : Images φ k b) (d : m.Valid b) (f : ∀ r, D (scalar φ r)=0) :
    Hodograph.Anchor D (φ (sc k)) (φ ∘ N) (φ ∘ U) (φ ∘ H)
      (scalar φ ∘ bearing b) (scalar φ ∘ x b.2.pair) := by
  refine ⟨?_,?_,?_,?_,?_,funext fun _ => f _,funext fun _ => f _⟩
  · rw [←map_dot,norm d,map_one]
  · rw [a.H_at,←map_dot,bearing,moment,dot_mul,cross_dot_l,mul_zero,map_zero]
  · rw [a.H_at,←map_dot,moment,cross_dot_r,map_zero]
  · intro e
    rw [a.H_at] at e
    have g : moment b=0 := by
      funext i
      exact (map_eq_zero_iff (scalar φ) (scalar φ).injective).mp (congrFun e i)
    rw [←map_cross,bearing,scaled_cross,show x b.1.pair ×₃ x b.2.pair=0 from g,smul_zero]
    exact funext fun _ => map_zero _
  rw [←eccentric_eval,a.A_at,a.H_at,eccentric,Hodograph.eccentric,Hodograph.eccentric]
  have z (x y : V ℝ) : scalar φ ∘ (x-y)=scalar φ ∘ x-scalar φ ∘ y :=
    funext fun _ => map_sub _ _ _
  rw [z,map_cross,smap]
  rfl

end
end Three.LineKepler
