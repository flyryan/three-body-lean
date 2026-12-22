import TurnSightPole

/-! The terminal logarithmic derivative vanishes at each fixed angular pole with nonzero base. -/
namespace Three.TurnSight
noncomputable section
open TurnField TurnRead TurnProject TurnAxis IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p : K[X]}
  {A H U W F x y L w' : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : K}


variable (t : LineField.Chart φ D Z δ)
include t

theorem vanishing (m : Axis δ a b h u v r s σ B w)
    (o : Recurrence D (IsoResidue.along D Z (IsoCover.base φ a b)) H N c)
    {i : K} (n : i≠0) (f : δ i=0) (l : IsoCover.read a b i≠0)
    (p : H∉(place t i).S) : Value (place t i) (ratio Z (c N)) 0 := by
  obtain ⟨k,j⟩:=TurnProject.order (place t i).loc p
  have z:=IsoCover.fixed_gap t f
  refine TurnPole.point (P:=place t i) (IsoCover.cross t l f n) j o
    t.dy (t.stableZ (prime_X_sub_C i)) z.2 ?_
  change Z (IsoResidue.along D Z (IsoCover.base φ a b) (IsoCover.gap φ i))=0
  rw [IsoResidue.along,z.2,z.1,mul_zero,mul_one,zero_sub,t.dy.neg,
    IsoCover.fixed_base t m.da m.db,neg_zero]

theorem low (m : Axis δ a b h u v r s σ B w) :
    full φ (IsoCover.base φ a b) (IsoCover.field φ u v r s) h σ B∉(place t w).S := by
  have n:=axis_gap t m
  refine small_pole (place t w).loc (clear_at t m m.point) (Value.small.mp (at_value t m)) n
    (at_c t w h).reg (square n B) ?_ ((map_ne_zero_iff _ t.inj).mpr (C_ne_zero.mpr m.rotating))
  rw [show φ (C B)=(φ.comp C) B from rfl,←map_inv₀]
  exact (at_c t w _).reg

end
end Three.TurnSight
