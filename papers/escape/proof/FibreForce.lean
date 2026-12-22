import FibreEnergy

/-! Pair by pair transformation of Newtonian accelerations. -/
namespace Three.RealPhase.Fibre
noncomputable section
open MvPolynomial ZPlane
variable {E : Type} [Field E] {g : Mix E} {A : Axes E} {m : Data}
  {φ : Phase →+* E} {h : ℝ} {F : E → E}

lemma weight (m : Data) (φ : Phase →+* E) (e) :
    φ (C (m.weight e))=scalar φ (m.coupling e)/(φ (rootVar e))^3 := by
  rw [Data.weight,map_mul,map_pow,map_mul,map_pow,div_eq_mul_inv,←inv_pow,←inverse];rfl

namespace Mix
variable (g A m h φ)

lemma part (u : Edge → ℝ) (i) :
    A.plus (φ ∘ m.forcePart u (edge i))=
      scalar φ (u (edge i))*(g.site A m h φ).attract i := by
  rw [Data.forcePart,smap,Axes.plus,A.comp_scale,map_mul,weight,Body.attract,g.side_plus]
  change (scalar φ (u (edge i))*(scalar φ (m.coupling (edge i))/φ (rootVar (edge i))^3))*
    A.plus (φ ∘ edgeP (edge i))=
    scalar φ (u (edge i))*(scalar φ (m.coupling (edge i))*A.plus (φ ∘ edgeP (edge i))/
      φ (rootVar (edge i))^3)
  ring

lemma sum_parts (u : Edge → ℝ) :
    A.plus (φ ∘ m.total u)=
      -tri (fun i => scalar φ (u (edge i))*(g.site A m h φ).attract i) := by
  have j (x : V Phase) : φ ∘ (-x)= -(φ ∘ x) := funext fun _ => map_neg _ _
  rw [Data.total,j,map_addv,map_addv,Axes.plus,A.comp_neg,A.comp_add,A.comp_add]
  exact congrArg Neg.neg (congrArg₂ (·+·)
    (congrArg₂ (·+·) (g.part A m φ h u 0) (g.part A m φ h u 1))
    (g.part A m φ h u 2))

end Mix

namespace Readout
variable (r : Readout m h φ F A g)
include r

lemma force₁ :
    A.plus (F ∘ speed₁ φ)= -(g.a*(g.site A m h φ).fx) := by
  have e : F ∘ speed₁ φ=φ ∘ (m.derivative ∘ edgeV .x) := funext fun _ => r.flow _
  rw [e,m.force_left,g.sum_parts A m φ h,Body.fx]
  simp only [tri,r.column₁,show (g.site A m h φ).a=g.dir from rfl]
  ring

lemma force₂ :
    A.plus (F ∘ speed₂ φ)= -(g.c*(g.site A m h φ).fx+g.b*(g.site A m h φ).fr) := by
  have e : F ∘ speed₂ φ=φ ∘ (m.derivative ∘ edgeV .y) := funext fun _ => r.flow _
  rw [e,m.force_right,g.sum_parts A m φ h,Body.fx,Body.fr]
  simp only [tri,r.column₂,show (g.site A m h φ).a=g.dir from rfl,
    show (g.site A m h φ).b=g.alt from rfl]
  ring

end Readout
end
end Three.RealPhase.Fibre
