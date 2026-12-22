import EqualFrameNormal

/-! Equilateral measurements force the Gram matrix used above. -/
namespace Three.EqualFrame
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial Ruler
variable {E : Type} [Field E] {X Y U W : V E} {D : E → E} {φ : Phase →+* E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


abbrev A (φ : Phase →+* E) := φ ∘ x position
abbrev B₂ (φ : Phase →+* E) := φ ∘ y position
abbrev P (φ : Phase →+* E) := φ ∘ x velocity
abbrev Q (φ : Phase →+* E) := φ ∘ y velocity

lemma sum_image (φ : Phase →+* E) (q : Idx → Phase) :
    φ ∘ B .z q=φ ∘ x q+φ ∘ y q:=funext fun _=>map_add φ _ _

lemma norm (φ : Phase →+* E) : A φ ⋆₃ A φ=φ (rootVar .x)^2 := by
  rw [←map_dot]
  change φ (IsoEqual.length .x)=_
  rw [IsoEqual.square,map_pow]

lemma common [CharZero E] {u v : V E} (a : v ⋆₃ v=u ⋆₃ u)
    (b : (u+v) ⋆₃ (u+v)=u ⋆₃ u) : u ⋆₃ v= -(u ⋆₃ u)/2 := by
  rw [dot_add,add_dot,add_dot,dot_comm v u,a] at b
  linear_combination b/2

theorem of_record [CharZero E] (o : IsoEqual.Record φ) : Shape (A φ) (B₂ φ) (P φ) (Q φ) := by
  have i : B₂ φ ⋆₃ B₂ φ=A φ ⋆₃ A φ := by
    rw [←map_dot,←map_dot];exact o.distances .y .x
  have j : Q φ ⋆₃ Q φ=P φ ⋆₃ P φ := by
    rw [←map_dot,←map_dot];exact o.speeds .y .x
  have k : B₂ φ ⋆₃ Q φ=A φ ⋆₃ P φ := by
    rw [←map_dot,←map_dot];exact o.rates .y .x
  refine ⟨?_,i,common i ?_,j,common j ?_,k,?_⟩
  · rw [norm];exact pow_ne_zero _ (Place.radius φ _)
  · have a:=o.distances .z .x
    rw [IsoEqual.length,IsoEqual.length,map_dot,map_dot,sum_image] at a
    exact a
  · have a:=o.speeds .z .x
    rw [IsoEqual.speed,IsoEqual.speed,map_dot,map_dot,sum_image] at a
    exact a
  have v : (A φ+B₂ φ) ⋆₃ (P φ+Q φ)=A φ ⋆₃ P φ := by
    have a:=o.rates .z .x
    rw [IsoEqual.rate,IsoEqual.rate,map_dot,map_dot,sum_image,sum_image] at a
    exact a
  rw [add_dot,dot_add,dot_add,k] at v
  linear_combination v

end
end Three.EqualFrame
