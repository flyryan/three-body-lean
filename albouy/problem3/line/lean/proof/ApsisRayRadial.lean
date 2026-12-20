import ApsisBlocksFinal

/-! At zero angular momentum the direction is fixed and the signed radial velocity is a free parameter. -/
namespace Three.ApsisRay
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial ApsisEnergy LineKepler
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E} {c : ℝ →+* E}
  {m : Data} {h t k : ℝ} {b r : Snapshot} {S : Set Snapshot}


theorem signed [LinearOrder E] [IsStrictOrderedRing E] {Q V₀ : V E} {K L : E}
    (a : Hodograph.Motion D K L Q V₀ 0) :
    D ∘ Q=0 ∧ ∃ z, V₀=z • Q ∧ D z≠0 := by
  have f := a.rotation
  rw [cross_zero,eq_comm,neg_eq_zero,smul_eq_zero] at f
  have g := f.resolve_left (pow_ne_zero _ a.size)
  have b := a.spin
  rw [scaled_cross,eq_comm,smul_eq_zero] at b
  obtain ⟨z,y⟩ := Symmetry.Gram.Coordinates.proportional (b.resolve_left a.size)
    (Umbilic.pos a.normal_ne).ne'
  refine ⟨g,z,y,fun s => ?_⟩
  have o := a.force
  rw [y,dif_smul a.law,g,s,zero_smul,smul_zero,zero_add] at o
  exact (smul_ne_zero (div_ne_zero (neg_ne_zero.mpr a.mass) (pow_ne_zero _ a.size))
    a.normal_ne) o.symm

def reals (c : ℝ →+* E) : Place.Link (RingHom.id ℝ) c where
  rel r s := c r=s
  const _ := rfl
  plus := fun a b => by rw [map_add,a,b]
  times := fun a b => by rw [map_mul,a,b]
  inverse := fun a _ => by rw [map_inv₀,a]
  vanish := fun h k => h.symm.trans (by rw [k,map_zero])

end
end Three.ApsisRay
