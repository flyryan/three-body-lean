import Evaluation

/-! Equations of motion as elements of the phase ring. No inverses except
constants and the three distance units are needed. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial
abbrev ι := embed domain

def edgeQ (e : Edge) := pos ∘ coords e
def edgeP (e : Edge) := coeffs (edgeQ e)
def edgeV : Edge → V Phase
  | .x => left domain
  | .y => right domain
  | .z => left domain + right domain

lemma embed_c (a : domain) : ι (C a)=C a.val := map_C _ _
lemma embed_v (i) : ι (X i)=X i := map_X _ _
lemma embed_line (r) : ι (C (line r))=C (constants r) := embed_c _
lemma embed_pos (p) : ι (C (pos p))=C (positions p) := embed_c _
lemma embed_dist (e) : ι (C (ρ e))=C (distance e) := embed_c _
lemma embed_recip (e) : ι (C (recip e))=C ((distance e)⁻¹) := embed_c _

namespace Data
variable (m : Data)

lemma embed_q (e) : ι ∘ edgeP e=m.system.q e := by
  funext i
  rw [System.q,m.coord]
  exact embed_pos _
lemma embed_velocity (e) : ι ∘ edgeV e=m.system.vel e := by
  funext i
  cases e
  · exact embed_v _
  · exact embed_v _
  · change ι (X (Sum.inl i)+X (Sum.inr i))=X (Sum.inl i)+X (Sum.inr i)
    rw [map_add,embed_v,embed_v]

def cl : Edge → ℝ
  | .x => m.m₁⁻¹+m.m₂⁻¹
  | .y => -m.m₂⁻¹
  | .z => m.m₁⁻¹
def cr : Edge → ℝ
  | .x => -m.m₂⁻¹
  | .y => m.m₂⁻¹+m.m₃⁻¹
  | .z => m.m₃⁻¹
lemma left_col (e) : constants (m.cl e)=m.system.lcol e := by
  cases e
  · exact map_add _ _ _
  · exact map_neg _ _
  · rfl
lemma right_col (e) : constants (m.cr e)=m.system.rcol e := by
  cases e
  · exact map_neg _ _
  · exact map_add _ _ _
  · rfl

def weight (e : Edge) : domain := line (m.coupling e) * (recip e)^3
def forceTerm (e : Edge) : Idx → domain :=
  pack ((line (m.cl e)*m.weight e) • edgeQ e) ((line (m.cr e)*m.weight e) • edgeQ e)
def forceCoord (i : Idx) : domain :=
  -(m.forceTerm .x i + m.forceTerm .y i + m.forceTerm .z i)
lemma weight_val (e) : (m.weight e).val=m.system.strength e := by
  change constants (m.coupling e) * ((distance e)⁻¹)^3=_
  rw [System.strength,m.rho,inv_pow,div_eq_mul_inv]
  rfl
lemma forceTerm_val (e i) : (m.forceTerm e i).val=m.system.push e i := by
  rw [System.push,m.coord,←m.left_col,←m.right_col,←m.weight_val]
  cases i <;> rfl
lemma forceCoord_val (i) : (m.forceCoord i).val=m.system.acceleration i := by
  rw [System.acceleration,←m.forceTerm_val,←m.forceTerm_val,←m.forceTerm_val]
  rfl

lemma flow_pos (i) : m.system.flow (ι (C (Q i)))=ι (X i) := by
  rw [embed_v,embed_c,System.flow_C]
  cases i with
  | inl i => exact m.system.free.posX i
  | inr i => exact m.system.free.posY i
lemma flow_line (r) : m.system.flow (ι (C (line r)))=0 := by
  rw [embed_line,System.flow_C]
  exact m.system.dc _ ⟨r,rfl⟩
lemma flow_vel (i) : m.system.flow (ι (X i))=ι (C (m.forceCoord i)) := by
  rw [embed_v,System.flow_X,embed_c,m.forceCoord_val]

def radial (e : Edge) : Phase := C (recip e)*(edgeP e ⋆₃ edgeV e)
lemma flow_length (e) : m.system.flow (ι (C (ρ e)))=ι (radial e) := by
  rw [embed_dist,System.flow_C,radial,map_mul,embed_recip,map_dot,m.embed_q,
    m.embed_velocity,←System.rho_rate,←m.rho,←mul_assoc,←map_mul,
    inv_mul_cancel₀ (m.system.rho_nz e),map_one,one_mul]
lemma flow_inv (e) :
    m.system.flow (ι (C (recip e)))=ι (-(C (recip e)^2*radial e)) := by
  have v : ι (C (ρ e))*ι (C (recip e))=1 := by
    rw [←map_mul,←map_mul,ρ_recip,map_one,map_one]
  have k := congrArg m.system.flow v
  rw [prodD m.system.flow_law,m.flow_length,m.system.flow_law.one] at k
  rw [map_neg,map_mul,map_pow]
  linear_combination ι (C (recip e)) * k - m.system.flow (ι (C (recip e))) * v
end Data
end
end Three.RealPhase
