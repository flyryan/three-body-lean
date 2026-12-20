import RealCover

/-! Arbitrary positive real masses and G. The position ring is the
smallest subring containing the Cartesian coordinates, the physical
distance roots, and their inverses. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial

structure Data where
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  G : ℝ
  h₁ : 0<m₁
  h₂ : 0<m₂
  h₃ : 0<m₃
  hG : 0<G

namespace Data
variable (m : Data)

def coupling : Edge → ℝ
  | .x => m.G*m.m₁*m.m₂
  | .y => m.G*m.m₂*m.m₃
  | .z => m.G*m.m₁*m.m₃
lemma coupling_pos (e) : 0<m.coupling e := by
  cases e
  · exact mul_pos (mul_pos m.hG m.h₁) m.h₂
  · exact mul_pos (mul_pos m.hG m.h₂) m.h₃
  · exact mul_pos (mul_pos m.hG m.h₁) m.h₃

lemma const_nz {r} (pos : 0<r) : constants r≠0 :=
  (map_ne_zero_iff _ constants.injective).mpr pos.ne'

def system : System ℝ K where
  P := cover
  H := chart
  D := streaming.choose
  free := streaming.choose_spec.1
  dc := streaming.choose_spec.2
  i := constants m.m₁⁻¹
  j := constants m.m₂⁻¹
  k := constants m.m₃⁻¹
  ic := ⟨_,rfl⟩
  jc := ⟨_,rfl⟩
  kc := ⟨_,rfl⟩
  ni := const_nz (inv_pos.mpr m.h₁)
  nj := const_nz (inv_pos.mpr m.h₂)
  nk := const_nz (inv_pos.mpr m.h₃)
  nij := by rw [←map_add];exact const_nz (add_pos (inv_pos.mpr m.h₁) (inv_pos.mpr m.h₂))
  njk := by rw [←map_add];exact const_nz (add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃))
  nik := by rw [←map_add];exact const_nz (add_pos (inv_pos.mpr m.h₁) (inv_pos.mpr m.h₃))
  nd := by
    rw [←map_mul,←map_mul,←map_mul,←map_add,←map_add]
    have a := inv_pos.mpr m.h₁
    have b := inv_pos.mpr m.h₂
    have c := inv_pos.mpr m.h₃
    exact const_nz (add_pos (add_pos (mul_pos a b) (mul_pos a c)) (mul_pos b c))
  κ := constants ∘ m.coupling
  coupling e := ⟨_,rfl⟩
  active e := const_nz (m.coupling_pos e)

lemma rho (e) : m.system.rho e=distance e := by cases e <;> rfl
lemma coord (e) : m.system.edge e=positions ∘ coords e := by
  cases e
  · rfl
  · rfl
  · exact (map_addv positions (left ℝ) (right ℝ)).symm
end Data

def Generates (B : Subring K) := Positions cover B ∧ ∀ e, (distance e)⁻¹∈B
def domain : Subring K where
  carrier := {a | ∀ B : Subring K, Generates B → a∈B}
  zero_mem' := fun B _ => B.zero_mem
  one_mem' := fun B _ => B.one_mem
  add_mem' := fun {_ _} h k B g => B.add_mem (h B g) (k B g)
  neg_mem' := fun {_} h B g => B.neg_mem (h B g)
  mul_mem' := fun {_ _} h k B g => B.mul_mem (h B g) (k B g)

lemma domain_le {B} (h : Generates B) : domain ≤ B := fun _ h' => h' B h
lemma domain_positions : Positions cover domain where
  const := fun _ h _ g => g.1.const h
  x i := fun _ h => h.1.x i
  y i := fun _ h => h.1.y i
  a := fun _ h => h.1.a
  b := fun _ h => h.1.b
  c := fun _ h => h.1.c
lemma domain_inverse (e) : (distance e)⁻¹∈domain := fun _ h => h.2 e
lemma domain_dist (e) : distance e∈domain := by
  cases e
  · exact domain_positions.a
  · exact domain_positions.b
  · exact domain_positions.c
lemma domain_const (r) : constants r∈domain := domain_positions.const ⟨r,rfl⟩

abbrev Phase := Poly domain

theorem classification (m : Data) {I : Ideal Phase} (h : Divisor I)
    (stable : Tangent I m.system.flow) :
    ∃ (F : InvariantPolynomial ℝ) (p : Phase), F≠0 ∧ p≠0 ∧
      embed domain p=m.system.classical F ∧ p∈I ∧ I∈(Ideal.span {p}).minimalPrimes :=
  m.system.classification domain_positions (fun e => m.rho e ▸ domain_inverse e) h stable

#print axioms classification
end
end Three.RealPhase
