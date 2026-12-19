module

public import Axis.Rotor

/-! The transverse coefficients are constant by the normal equation of motion. -/
@[expose] public section
noncomputable section
namespace Axis
open Four Tilt Finset
open scoped Matrix
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Roots F]
    {D : Derivation ℤ F F} {m b z : Label→F} {q v : Row Label F}
    {i j k l : Label} {L u : V F}


variable {x : Label→F}
structure Platform (D : Derivation ℤ F F) (m : Label→F) (q : Row Label F)
    (L u : V F) (x b : Label→F)  : Prop extends Board q L u x b where
  run : Flow D q m
  mass_center : ∑ i,m i • q i=0
  moment : L=spin m q (fun i => diffV D (q i))

namespace Platform
variable (p : Platform D m q L u x b)
include p

theorem still : diffV D L=0 := by
  rw [p.moment]
  exact fixed_spin p.run

theorem rotation : (L ⨯₃ u) ⬝ᵥ diffV D u≠0 := by
  intro h
  apply (dot_pos p.axis).ne'
  rw [p.outward p.still p.moment,h,mul_zero]

theorem norm : ∑ i,m i*b i^2≠0 := by
  intro h
  apply (dot_pos p.axis).ne'
  rw [p.outward p.still p.moment,h,zero_mul]

theorem orth_x : ∑ i,m i*b i*x i=0 := p.side p.still p.moment

omit [IsStrictOrderedRing F] in
theorem out (i) : (L ⨯₃ u) ⬝ᵥ q i=0 := by
  rw [p.repr,dotProduct_add,dotProduct_smul,dotProduct_smul,dot_normal,dot_normal',
    smul_zero,smul_zero,zero_add]

omit [IsStrictOrderedRing F] in
theorem radial (i) : (L ⨯₃ u) ⬝ᵥ diffV D (diffV D (q i))=0 := by
  rw [p.run.newton,force,dotProduct_sum]
  simp only [dotProduct_smul,dotProduct_sub,p.out,sub_zero,smul_zero,sum_const_zero]

theorem scalar (i) :
    b i*((L ⨯₃ u) ⬝ᵥ diffV D (diffV D u))+
      2*D (b i)*((L ⨯₃ u) ⬝ᵥ diffV D u)=0 := by
  have h := p.radial i
  rw [p.diff p.still i] at h
  simp only [diffV_add,diffV_mul,p.still,dotProduct_add,dotProduct_smul,
    dotProduct_zero,dot_normal,dot_normal',smul_eq_mul] at h
  linear_combination h

theorem const (i) : D (b i)=0 := by
  obtain ⟨j,hj⟩ := p.pivot
  have h := p.scalar j
  rw [hj,one_mul,D.map_one_eq_zero,mul_zero,zero_mul,add_zero] at h
  have g := p.scalar i
  rw [h,mul_zero,zero_add] at g
  exact (mul_eq_zero.mp ((mul_eq_zero.mp g).resolve_right p.rotation)).resolve_left two_ne_zero

theorem accel (i) :
    force m q i = D (D (x i)) • L + b i • diffV D (diffV D u) := by
  rw [←p.run.newton,p.diff p.still i,p.const,zero_smul,add_zero,diffV_add,
    diffV_mul,p.still,smul_zero,zero_add,diffV_mul,p.const,zero_smul,add_zero]

end Platform
end Axis
