import FibreMotion

/-! No dimension-one generic velocity fibre at zero angular momentum.
The prime version is algebraic, with no hypothesis of reality of its
points or regularity of its projection. -/
namespace Three.RealPhase.Data
noncomputable section
open Fibre
variable {m : Data} {h : ℝ} {P : Ideal Phase} {ℓ : V ℝ}

theorem horizontal_zero (p : P.IsPrime) (w : Horizontal P) (a : m.joint h 0≤P)
    (d : m.Invariant P) : P.height≤4 ∨ 6≤P.height := by
  apply Three.System.into_closed (A:=Phase ⧸ P)
  intro E _ _ j i
  let φ := j.comp (Ideal.Quotient.mk P)
  let : CharZero E := charZero_into (φ.comp sc)
  have k (x) : φ x=0 ↔ x∈P := by
    rw [show φ x=j (Ideal.Quotient.mk P x) from rfl,map_eq_zero_iff j i]
    exact Ideal.Quotient.eq_zero_iff_mem
  have e : RingHom.ker φ=P := by ext x;exact k x
  have b : Rule φ (φ ∘ m.derivative) := m.law.post φ
  obtain ⟨F,f,t⟩ := (descend b (fun x u => (k _).mpr (d x ((k _).mp u)))).total
  obtain ⟨q,r⟩ := joint_le.mp a
  have o : Fibre.Orbit m h φ F := by
    refine ⟨f,fun x => t _ _ ⟨x,rfl,rfl⟩,?_,?_⟩
    · funext l
      have v := (k _).mpr (r l)
      rw [map_sub,Pi.zero_apply,map_zero,map_zero,sub_zero] at v
      exact v
    · have v := (k _).mpr q
      rw [map_sub,sub_eq_zero] at v
      exact v
  rw [←e]
  exact o.bounds (by rwa [e])

theorem horizontal_gap (p : P.IsPrime) (w : Horizontal P) (a : m.joint h ℓ≤P)
    (d : m.Invariant P) : P.height≤4 ∨ 6≤P.height := by
  by_cases l : ℓ=0
  · subst ℓ;exact horizontal_zero p w a d
  exact (joint_gap l a d).imp_left fun v => v.1.le

end
end Three.RealPhase.Data
