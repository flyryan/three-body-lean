import TurnAxisAction

/-! No simple pole of the Newtonian potential disappears after the centrifugal term is added. -/
namespace Three.TurnAxis
noncomputable section
open TurnField TurnRead TurnTest TurnProject IsoCover IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p : K[X]}
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : K}


variable (t : LineField.Chart φ D Z δ)
include t

omit [CharZero K] [CharZero E] in
theorem support (n : gap φ A σ≠0) (k : B≠0) (F : E) (h : K) :
    Support φ A F (full φ A F h σ B) := by
  intro p j i u l v
  have x:=square n B
  refine survives (x:=gap φ A σ) l v (image _ _ _) ((atPrime φ j).sub_mem i (image φ j (C σ))) ?_ ?_ ?_
  · rw [x]
    exact image _ _ _
  · rw [x,show φ (C B)=(φ.comp C) B from rfl,←map_inv₀]
    exact image _ _ _
  rw [x]
  exact (map_ne_zero_iff _ t.inj).mpr (C_ne_zero.mpr k)

theorem axis_gap (g : Axis δ a b h u v r s σ B w) : gap φ (base φ a b) σ ≠ 0 :=
  (shift_value t one_ne_zero a b σ).ne (sub_ne_zero.mpr g.gap1)

theorem at_value (g : Axis δ a b h u v r s σ B w) :
    Value (place t w) (gap φ (base φ a b) σ) 0 := by
  simpa only [g.root,sub_self] using shift_value t g.point a b σ

end
end Three.TurnAxis
