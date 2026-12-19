import SphereMinimal

/-! The two conjugate momenta, multiplied by total mass, in terms of pair velocities. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {E L : Type} [Field E] [Field L] {g : ℝ →+* E} {f : ℝ →+* L}
  {Q U V₁ W A : Idx → E} {q u v w : Idx → L} {a b : E} {m : Data}


lemma invCoefficients (m : Data) :
    m.mass*m.det⁻¹*(m.m₂⁻¹+m.m₃⁻¹)=m.m₁*m.m₂+m.m₁*m.m₃ ∧
    m.mass*m.det⁻¹*m.m₂⁻¹=m.m₁*m.m₃ ∧
    m.mass*m.det⁻¹*(m.m₁⁻¹+m.m₂⁻¹)=m.m₂*m.m₃+m.m₁*m.m₃ := by
  have a := m.h₁.ne'
  have b := m.h₂.ne'
  have c := m.h₃.ne'
  have d : m.mass*m.det⁻¹=m.m₁*m.m₂*m.m₃ := by
    apply mul_right_cancel₀ m.det_pos.ne'
    rw [mul_assoc,inv_mul_cancel₀ m.det_pos.ne',mul_one,Data.mass,Data.det]
    field_simp
    ring
  rw [d]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
  field_simp

lemma first (m : Data) :
    sc m.mass • m.P₁=sc (m.m₁*m.m₂) • edgeV .x+sc (m.m₁*m.m₃) • edgeV .z := by
  change sc m.mass • (sc m.det⁻¹ • (sc (m.m₂⁻¹+m.m₃⁻¹) • edgeV .x+
    sc m.m₂⁻¹ • edgeV .y))=_
  rw [smul_smul,smul_add,smul_smul,smul_smul,←map_mul,←map_mul,←map_mul,
    (invCoefficients m).1,(invCoefficients m).2.1,map_add,add_smul,add_assoc,←smul_add]
  rfl

lemma second (m : Data) :
    sc m.mass • m.P₂=sc (m.m₂*m.m₃) • edgeV .y+sc (m.m₁*m.m₃) • edgeV .z := by
  change sc m.mass • (sc m.det⁻¹ • (sc m.m₂⁻¹ • edgeV .x+
    sc (m.m₁⁻¹+m.m₂⁻¹) • edgeV .y))=_
  rw [smul_smul,smul_add,smul_smul,smul_smul,←map_mul,←map_mul,←map_mul,
    (invCoefficients m).2.2,(invCoefficients m).2.1,map_add,add_smul,add_left_comm,←smul_add]
  rfl

end
end Three.Sphere
