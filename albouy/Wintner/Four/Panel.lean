module

public import Four.Parallel

/-! The constant-coordinate plane in a moving orthonormal frame. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F : Type} [Field F] {D : Derivation ℤ F F}
  {e f n u v : V F} {r : F}

def Panel (D : Derivation ℤ F F) (e f u : V F) :=
  ∃ a ∈ still D, ∃ b ∈ still D, u = a • e + b • f

namespace Panel

theorem left : Panel D e f e :=
  ⟨1,(still D).one_mem,0,(still D).zero_mem,by rw [one_smul,zero_smul,add_zero]⟩
theorem right : Panel D e f f :=
  ⟨0,(still D).zero_mem,1,(still D).one_mem,by rw [one_smul,zero_smul,zero_add]⟩
theorem origin : Panel D e f 0 :=
  ⟨0,(still D).zero_mem,0,(still D).zero_mem,by rw [zero_smul,zero_smul,zero_add]⟩

theorem scale (p : Panel D e f u) (h : r ∈ still D) : Panel D e f (r • u) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := p
  exact ⟨_,(still D).mul_mem h ha,_,(still D).mul_mem h hb,by rw [smul_add,smul_smul,smul_smul]⟩

theorem plus (p : Panel D e f u) (q : Panel D e f v) : Panel D e f (u+v) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := p
  obtain ⟨c,hc,d,hd,rfl⟩ := q
  exact ⟨_,(still D).add_mem ha hc,_,(still D).add_mem hb hd,by module⟩

theorem sub (p : Panel D e f u) (q : Panel D e f v) : Panel D e f (u-v) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := p
  obtain ⟨c,hc,d,hd,rfl⟩ := q
  exact ⟨_,(still D).sub_mem ha hc,_,(still D).sub_mem hb hd,by module⟩

theorem sum {ι : Type} (u : ι → V F) (h : ∀ i, Panel D e f (u i)) (s : Finset ι) :
    Panel D e f (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact origin
  | @insert i s n ih => rw [Finset.sum_insert n];exact (h i).plus ih

theorem projections (p : Panel D e f u) (t : Ortho e f n) :
    D (u ⬝ᵥ e) = 0 ∧ D (u ⬝ᵥ f) = 0 ∧ u ⬝ᵥ n = 0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := p
  simp only [add_dotProduct,smul_dotProduct,t.en,t.fe,t.fn,t.ef,t.ez,t.fz,
    smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]
  exact ⟨ha,hb,trivial⟩

theorem norm (p : Panel D e f u) (t : Ortho e f n) : u ⬝ᵥ u ∈ still D := by
  obtain ⟨a,ha,b,hb,rfl⟩ := p
  simp only [add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,t.en,t.fe,t.fn,t.ef,
    smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]
  exact (still D).add_mem ((still D).mul_mem ha ha) ((still D).mul_mem hb hb)

theorem decode (p : Panel D e f (r⁻¹ • u)) (hr : r ≠ 0) :
    ∃ a ∈ still D, ∃ b ∈ still D, u = a • (r • e) + b • (r • f) := by
  obtain ⟨a,ha,b,hb,h⟩ := p
  refine ⟨a,ha,b,hb,?_⟩
  rw [←smul_inv_smul₀ hr u,h]
  module

end Panel
end Four
