import Gravity

/-! Concrete representatives of the four conserved forms. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial

lemma smap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) (x : V R) :
    f ∘ (a • x)=f a • (f ∘ x) := funext fun _ => map_mul _ _ _

namespace Data
variable (m : Data)
def det := m.m₁⁻¹*m.m₂⁻¹+m.m₁⁻¹*m.m₃⁻¹+m.m₂⁻¹*m.m₃⁻¹
lemma det_pos : 0<m.det := by
  have a := inv_pos.mpr m.h₁
  have b := inv_pos.mpr m.h₂
  have c := inv_pos.mpr m.h₃
  exact add_pos (add_pos (mul_pos a b) (mul_pos a c)) (mul_pos b c)
lemma det_eq : constants m.det=m.system.det := by
  rw [det,map_add,map_add,map_mul,map_mul,map_mul]
  rfl

def P₁ : V Phase :=
  (C (line m.det⁻¹):Phase) • ((C (line (m.m₂⁻¹+m.m₃⁻¹)):Phase) • edgeV .x+
    (C (line m.m₂⁻¹):Phase) • edgeV .y)
def P₂ : V Phase :=
  (C (line m.det⁻¹):Phase) • ((C (line m.m₂⁻¹):Phase) • edgeV .x+
    (C (line (m.m₁⁻¹+m.m₂⁻¹)):Phase) • edgeV .y)
def T : Phase := C (line (2:ℝ)⁻¹)*(edgeV .x ⋆₃ m.P₁+edgeV .y ⋆₃ m.P₂)
def term (e : Edge) := line (m.coupling e)*recip e
def U : Phase := C (m.term .x+m.term .y+m.term .z)
def H : Phase := m.T-m.U
def L : V Phase := edgeP .x ×₃ m.P₁ + edgeP .y ×₃ m.P₂

lemma embed_p₁ : ι ∘ m.P₁=m.system.first (m.system.vel .x) (m.system.vel .y) := by
  rw [P₁,smap,map_addv,smap,smap,m.embed_velocity,m.embed_velocity,embed_line,embed_line,
    embed_line,map_inv₀,m.det_eq,map_add constants]
  rfl
lemma embed_p₂ : ι ∘ m.P₂=m.system.second (m.system.vel .x) (m.system.vel .y) := by
  rw [P₂,smap,map_addv,smap,smap,m.embed_velocity,m.embed_velocity,embed_line,embed_line,
    embed_line,map_inv₀,m.det_eq,map_add constants]
  rfl
lemma embed_T : ι m.T=m.system.kin := by
  rw [T,map_mul,embed_line,map_inv₀,map_ofNat,map_add,map_dot,map_dot,m.embed_velocity,
    m.embed_velocity,m.embed_p₁,m.embed_p₂]
  rfl
lemma term_val (e) : (m.term e).val=m.system.pot e := by
  rw [System.pot,div_eq_mul_inv,m.rho]
  rfl
lemma embed_U : ι m.U=C m.system.potential := by
  rw [U,embed_c,System.potential,←m.term_val,←m.term_val,←m.term_val]
  rfl
lemma embed_H : ι m.H=m.system.energy := by rw [H,map_sub,m.embed_T,m.embed_U];rfl
lemma embed_L : ι ∘ m.L=m.system.ang := by
  rw [L,map_addv,map_cross,map_cross,m.embed_q,m.embed_q,m.embed_p₁,m.embed_p₂]
  rfl

lemma rel_C (r) : m.relation (C r)=C (line r) := by
  apply embed_inj domain
  rw [m.relation_emb,System.classical_C,embed_line];rfl
lemma rel_H : m.relation (X none)=m.H := by
  apply embed_inj domain
  rw [m.relation_emb,System.classical_X,m.embed_H];rfl
lemma rel_L (j) : m.relation (X (some j))=m.L j := by
  apply embed_inj domain
  rw [m.relation_emb,System.classical_X]
  exact (congrFun m.embed_L j).symm
lemma D_H : m.derivative m.H=0 := by rw [←m.rel_H,m.constant_relation]
lemma D_L (j) : m.derivative (m.L j)=0 := by rw [←m.rel_L,m.constant_relation]

end Data
end
end Three.RealPhase
