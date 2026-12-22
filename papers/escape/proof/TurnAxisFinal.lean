import TurnAxisSpot

/-! The two critical observations of the full rotating chart. -/
namespace Three.TurnAxis
noncomputable section
open TurnField TurnRead TurnTest TurnProject IsoCover IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p : K[X]}
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : K}


variable (t : LineField.Chart φ D Z δ)

def watch (A F : E) (h σ B y i : K) :=
  Spot (place t y) D Z A (full φ A F h σ B) (part φ A F σ B) F i

include t

theorem ends (g : Axis δ a b h u v r s σ B w) :
    watch t (base φ a b) (field φ u v r s) h σ B 1 (b*s) ∧
    watch t (base φ a b) (field φ u v r s) h σ B (-1) (-(b*s)) := by
  obtain ⟨m,q⟩:=IsoCover.ends t g.toFixed
  obtain ⟨j,d⟩:=readings t g.toFixed
  have k:=fixed_base t g.da g.db
  have y:=homogeneity t g.toFixed
  have l:=weight t (axis_gap t g) k g.fixed g.scaling
  have p:δ (-1)=0:=by rw [t.dz.neg,t.dz.one,neg_zero]
  exact ⟨critical t m t.dz.one j ((shift_value t one_ne_zero a b σ).unit (sub_ne_zero.mpr g.gap1))
    k y g.fixed g.dh l,critical t q p d ((shift_value t (by norm_num : (-1:K)≠0) a b σ).unit
      (sub_ne_zero.mpr g.gap2)) k y g.fixed g.dh l⟩

theorem conditions (g : Axis δ a b h u v r s σ B w) :
    IsoGlobal.Conditions φ D Z (base φ a b) (field φ u v r s) := by
  have m:Fixed δ a b 0 u v r s:={g.toFixed with dh:=t.dz.zero}
  simpa only [map_zero,zero_add] using IsoCover.conditions t m

end
end Three.TurnAxis
