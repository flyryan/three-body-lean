module

public import Axis.Platform
public import Axis.Shape

/-! Rescale the coordinate along the axis by a common factor. -/
@[expose] public section
noncomputable section
namespace Axis
open Four Tilt Finset
open scoped Matrix
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Roots F]
    {D : Derivation ℤ F F} {m b z : Label→F} {q v : Row Label F}
    {i j k l : Label} {L u : V F}

variable {x : Label→F}
namespace Platform
variable (p : Platform D m q L u x b)
include p


omit [IsStrictOrderedRing F] in
theorem lin (c : Label → F) :
    ∑ i,c i • q i = (∑ i, c i*x i) • L + (∑ i, c i*b i) • u := by
  simp only [p.repr,smul_add,smul_smul,sum_add_distrib,←sum_smul]

theorem centers : (∑ i,m i*x i)=0 ∧ (∑ i,m i*b i)=0 :=
  independent p.free ((p.lin m).symm.trans p.mass_center)

theorem full {c : F} (g : NoRelation D b (fun i => c*x i)) :
    Full D m b (fun i => c*x i) where
  mass := p.run.fixed
  fixed i := p.const i
  nz i := (p.run.pos i).ne'
  axes := p.norm
  center := p.centers.2
  mean := by
    simp only [mul_left_comm (m _) c, ←mul_sum,p.centers.1,mul_zero]
  orth := by
    simp only [mul_left_comm (m _ * _) c, ←mul_sum,p.orth_x,mul_zero]
  free := g

omit [IsStrictOrderedRing F] in
theorem dependent {c : F} (nc : c≠0) (g : ¬NoRelation D b (fun i => c*x i)) :
    ∃ a, Depend D q a ∧ ∃ i,a i≠0 := by
  unfold NoRelation at g
  push Not at g
  obtain ⟨a,f,h,t,s,i,n⟩ := g
  refine ⟨a,⟨f,h,?_⟩,i,n⟩
  simp only [mul_left_comm (a _) c,←mul_sum] at s
  rw [p.lin,(mul_eq_zero.mp s).resolve_left nc,t,zero_smul,zero_smul,zero_add]

theorem constraint (t : Label → F) (e : ∑ i,m i*b i*t i=0) :
    ∑ i, m i*t i*(force m q i ⬝ᵥ u)=0 := by
  have h (i) : m i*t i*(force m q i ⬝ᵥ u) =
      m i*b i*t i*(diffV D (diffV D u) ⬝ᵥ u) := by
    rw [p.accel,add_dotProduct,smul_dotProduct,p.orth,smul_zero,zero_add,smul_dotProduct,smul_eq_mul]
    ring
  simp only [h,←sum_mul,e,zero_mul]

omit [IsStrictOrderedRing F] in
theorem dot (i j : Label) :
    (q j-q i) ⬝ᵥ u=(b j-b i)*(u ⬝ᵥ u) := by
  simp only [sub_dotProduct,p.repr,add_dotProduct,smul_dotProduct,p.orth,smul_eq_mul,
    mul_zero,zero_add,sub_mul]

end Platform
end Axis
