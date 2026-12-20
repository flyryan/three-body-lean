import RulerSpin

/-! An active vertical change fixes all three components of the angular vector, for any prescribed vector. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}


def moment (m : Data) :=
  rot (sc (m.m₁*m.m₂)) (sc (m.m₂*m.m₃)) (sc (m.m₁*m.m₃)) position velocity

lemma read (p : r∈m.shell h ℓ) : observe (relative r) ∘ moment m=m.mass • ℓ := by
  rw [moment,map_rot,read_q p.1,read_v p.1,read_scalar p.1,read_scalar p.1,read_scalar p.1]
  change wedge m r.1.pair r.2.pair=_
  have c := p.1.2.1
  unfold Centered at c
  rw [absolute,c,zero_cross,sub_zero,p.2.2]

lemma At.value (w : At m h ℓ S φ) :
    rot (φ (sc (m.m₁*m.m₂))) (φ (sc (m.m₂*m.m₃))) (φ (sc (m.m₁*m.m₃)))
      (φ ∘ position) (φ ∘ velocity)=φ ∘ sc ∘ (m.mass • ℓ) := by
  rw [←map_rot]
  funext i
  change φ (moment m i)=φ (sc ((m.mass • ℓ) i))
  rw [←sub_eq_zero,←map_sub,w.vanishes]
  rintro _ ⟨r,j,rfl⟩
  rw [map_sub,read_scalar (w.valid r j),sub_eq_zero]
  exact congrFun (read (w.level j)) i

lemma At.constant (w : At m h ℓ S φ) (d : Law Z) (u : Fibre.Fixes φ Z) :
    rot (φ (sc (m.m₁*m.m₂))) (φ (sc (m.m₂*m.m₃))) (φ (sc (m.m₁*m.m₃)))
      (φ ∘ position) (Z ∘ φ ∘ velocity)=0 := by
  obtain ⟨c,g⟩ := (Fibre.fixes_iff d).mp u
  have f : Z ∘ φ ∘ position=0 := funext g
  rw [←dif_rot d (c _) (c _) (c _) f,w.value]
  funext i
  exact c _

end
end Three.Ruler
