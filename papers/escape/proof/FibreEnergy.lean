import FibrePairing

namespace Three.RealPhase.Fibre
noncomputable section
open MvPolynomial ZPlane
variable {E : Type} [Field E] {g : Mix E} {A : Axes E} {m : Data}
  {φ : Phase →+* E} {h : ℝ} {F : E → E}

lemma inverse (φ : Phase →+* E) (e) : φ (invVar e)=(φ (rootVar e))⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [←map_mul,inverses,map_one])).symm

lemma term (m : Data) (φ : Phase →+* E) (e) :
    φ (C (m.term e))=scalar φ (m.coupling e)/φ (rootVar e) := by
  rw [Data.term,map_mul,map_mul,div_eq_mul_inv,←inverse];rfl

lemma potential (g : Mix E) (A : Axes E) (m : Data) (h : ℝ) (φ : Phase →+* E) :
    φ m.U=(g.site A m h φ).potential := by
  have s (a b : domain) : (C (a+b):Phase)=C a+C b := (C : domain →+* Phase).map_add' a b
  rw [Data.U,s,s,map_add,map_add,term,term,term];rfl

lemma kinetic [CharZero E] (m : Data) (φ : Phase →+* E) :
    2*φ m.T=speed₁ φ ⋆₃ (φ ∘ m.P₁)+speed₂ φ ⋆₃ (φ ∘ m.P₂) := by
  change 2*φ (sc (2:ℝ)⁻¹*(_ ⋆₃ _+_ ⋆₃ _))=_
  rw [map_mul,map_add,map_dot,map_dot,←mul_assoc,
    show φ (sc (2:ℝ)⁻¹)=(2:E)⁻¹ by
      change scalar φ (2:ℝ)⁻¹=_
      rw [map_inv₀,map_ofNat],mul_inv_cancel₀ (by norm_num),one_mul]

theorem Readout.energy_eq [CharZero E] (r : Readout m h φ F A g) :
    F (g.site A m h φ).x*F (g.site A m h φ).y+
      F (g.site A m h φ).r*F (g.site A m h φ).d=(g.site A m h φ).speed := by
  have k := r.energy
  rw [Data.H,map_sub,potential g A m h] at k
  rw [r.speed_eq,←kinetic,Body.speed,eq_add_of_sub_eq k];rfl

end
end Three.RealPhase.Fibre
