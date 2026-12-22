import IsoCoverFar

/-! No positive-degree recurrence for the four-pole family. -/
namespace Three.IsoCover
noncomputable section
open IsoResidue IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H : E} {N : ℕ} {c : ℕ → E} {a b h u v r s w : K}


variable (t : LineField.Chart φ D Z δ)
include t

theorem conditions (g : Fixed δ a b h u v r s) :
    IsoGlobal.Conditions φ D Z (base φ a b) (φ (C h)+field φ u v r s) :=
  ⟨away t g,here t a b,start t g,far t h u v r s,far_speed t a b,far_slope t a b⟩

theorem impossible (g : Fixed δ a b h u v r s) (k : 0<N) :
    ¬ Recurrence D (IsoResidue.along D Z (base φ a b)) (φ (C h)+field φ u v r s) N c := by
  intro e
  have d : Z (φ (C h))=0 := by rw [(t.value h).2,g.dh,map_zero,map_zero]
  obtain ⟨m,n⟩:=ends t g
  obtain ⟨i,j⟩:=readings t g
  exact IsoGlobal.impossible t (conditions t g) (fixed_base t g.da g.db)
    (t.value h).1 d (homogeneity t g) (nonzero t g) m n i j
    (mul_ne_zero g.origin g.altitude) e k
end
end Three.IsoCover
