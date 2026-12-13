module

public import ThreeBody.FlyPhysicalTime
public import ThreeBody.EscapeJacobi

/-! # Recovering physical velocity, energy and angular momentum from the lift -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {p : Phase}

def velocity (p : Phase) : ℂ := (2:ℂ) * rate p / conj (root p)
def acceleration (p : Phase) := (-2:ℝ) • pull (base p) + (pull (minus p) - pull (plus p))

lemma root_ne (hp : 0 < length p) : root p ≠ 0 := by
  intro he
  simp [length,he] at hp

lemma product (p : Phase) : root p * conj (root p) = (length p:ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,length]

lemma speed_product (hf : defect p = 1) :
    rate p * conj (rate p) = 1 + (innerEnergy p:ℂ)*length p := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h : ‖rate p‖^2 = 1 + innerEnergy p * length p := by unfold defect at hf; linarith
  rw [h,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]

lemma velocity_eq (hp : 0 < length p) :
    (length p)⁻¹ • ((2:ℝ) • flowBase p) = velocity p := by
  have hn := root_ne hp
  have hm : conj (root p) ≠ 0 := by simpa using hn
  simp only [Complex.real_smul,flowBase,velocity,Complex.ofReal_inv,Complex.ofReal_ofNat,
    ← product]
  field_simp

lemma energy_recovered (hp : 0 < length p) (hf : defect p = 1) :
    ‖velocity p‖^2/4 + ‖speed p‖^2/3 - ‖base p‖⁻¹ - ‖minus p‖⁻¹ - ‖plus p‖⁻¹ = energy p := by
  have he : ‖velocity p‖^2/4 = innerEnergy p + (length p)⁻¹ := by
    have ha : ‖rate p‖^2 = 1 + innerEnergy p * length p := by unfold defect at hf; linarith
    rw [velocity,norm_div,norm_mul,Complex.norm_conj,div_pow,mul_pow,ha]
    norm_num [show ‖root p‖ ^ 2 = length p from rfl]
    field_simp
    ring
  rw [he,base_norm,energy]
  ring

lemma angular_product (p : Phase) :
    area (base p) (flowBase p) = length p * area (root p) (rate p) := by
  rw [length,Complex.sq_norm,Complex.normSq_apply]
  simp [area,base,flowBase,pow_two]
  ring

lemma spin_recovered (hp : 0 < length p) :
    cross (base p) (velocity p)/2 + 2/3 * cross (outer p) (speed p) = spin p := by
  change area (base p) (velocity p)/2 + 2/3 * area (outer p) (speed p) = _
  rw [← velocity_eq hp,area_scale,area_scale,angular_product,spin]
  field_simp

end ThreeBody.Release.Escape.Lift
