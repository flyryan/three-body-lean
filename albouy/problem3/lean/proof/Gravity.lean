import Cartesian

/-! The three individual accelerations and their two differences. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial
variable {q : Point} (h : Apart q)

lemma at_q (v : Point) (e) : atState h v ∘ edgeP e=edgeAt q e :=
  funext fun _ => (at_C _ _ _).trans (value_pos h _)
lemma at_v (v : Point) (e) : atState h v ∘ edgeV e=edgeAt v e := by
  cases e
  · exact funext fun i => (at_X _ _ _).trans (at_x v i).symm
  · exact funext fun i => (at_X _ _ _).trans (at_y v i).symm
  · rw [edgeV,map_addv,at_z]
    exact congrArg₂ (·+·)
      (show atState h v ∘ left domain=edgeAt v .x from
        funext fun i => (at_X _ _ _).trans (at_x v i).symm)
      (show atState h v ∘ right domain=edgeAt v .y from
        funext fun i => (at_X _ _ _).trans (at_y v i).symm)

lemma at_radial (v : Point) (e) :
    atState h v (Data.radial e)=(dist q e)⁻¹*(edgeAt q e ⋆₃ edgeAt v e) := by
  rw [Data.radial,map_mul,at_C,value_inv,map_dot,at_q,at_v]

namespace Data
variable (m : Data)

def pull (M : ℝ) (x : V ℝ) : V ℝ := (m.G*M/(len x)^3) • x

def acceleration (p : Triple) : Triple :=
  ⟨m.pull m.m₂ (p.b-p.a)+m.pull m.m₃ (p.c-p.a),
    m.pull m.m₃ (p.c-p.b)-m.pull m.m₁ (p.b-p.a),
    -(m.pull m.m₁ (p.c-p.a)+m.pull m.m₂ (p.c-p.b))⟩

lemma centered_force (p) : m.Centered (m.acceleration p) := by
  funext j
  simp only [acceleration,pull,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.sub_apply,
    Pi.zero_apply,smul_eq_mul]
  ring

def leftMass : Edge → ℝ
  | .x => m.m₁+m.m₂
  | .y => -m.m₃
  | .z => m.m₃
def rightMass : Edge → ℝ
  | .x => -m.m₁
  | .y => m.m₂+m.m₃
  | .z => m.m₁

lemma cl_coupling (e) : m.cl e*m.coupling e=m.G*m.leftMass e := by
  have a := m.h₁.ne'
  have b := m.h₂.ne'
  cases e <;> simp only [cl,coupling,leftMass] <;> field_simp;ring
lemma cr_coupling (e) : m.cr e*m.coupling e=m.G*m.rightMass e := by
  have b := m.h₂.ne'
  have c := m.h₃.ne'
  cases e <;> simp only [cr,coupling,rightMass] <;> field_simp;ring

lemma value_weight (e) : value h (m.weight e)=m.coupling e/(dist q e)^3 := by
  rw [weight,map_mul,value_line,map_pow,value_inv,inv_pow,div_eq_mul_inv]
lemma value_left (e i) :
    value h (m.forceTerm e (Sum.inl i))=m.G*m.leftMass e/(dist q e)^3 * edgeAt q e i := by
  change value h (line (m.cl e)*m.weight e*pos (coords e i))=_
  rw [map_mul,map_mul,value_line,m.value_weight h,value_pos,←mul_div_assoc,m.cl_coupling]
  rfl
lemma value_right (e i) :
    value h (m.forceTerm e (Sum.inr i))=m.G*m.rightMass e/(dist q e)^3 * edgeAt q e i := by
  change value h (line (m.cr e)*m.weight e*pos (coords e i))=_
  rw [map_mul,map_mul,value_line,m.value_weight h,value_pos,←mul_div_assoc,m.cr_coupling]
  rfl

theorem newton {p : Triple} (a : Apart p.pair) (i) :
    value a (m.forceCoord i)=(m.acceleration p).pair i := by
  rw [forceCoord,map_neg,map_add,map_add]
  cases i with
  | inl i =>
    simp only [value_left,leftMass,p.dist_x,p.dist_y,p.dist_z,p.ex,p.ey,p.ez]
    simp only [acceleration,Triple.pair,pack,Sum.elim_inl,pull,Pi.smul_apply,Pi.add_apply,
      Pi.sub_apply,smul_eq_mul]
    ring
  | inr i =>
    simp only [value_right,rightMass,p.dist_x,p.dist_y,p.dist_z,p.ex,p.ey,p.ez]
    simp only [acceleration,Triple.pair,pack,Sum.elim_inr,pull,Pi.smul_apply,Pi.add_apply,
      Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
    ring

lemma velocity_rate {p : Triple} (a : Apart p.pair) (v) (i) :
    atState a v (m.derivative (X i))=(m.acceleration p).pair i := by
  rw [m.Dv,at_C,m.newton]
lemma position_rate (v : Point) (i) :
    atState h v (m.derivative (C (Q i)))=v i := by rw [m.Dq,at_X]

#print axioms newton
end Data
end
end Three.RealPhase
