module

public import Chords.Force

/-! The affine dependence expressing one label in a corner chart. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable [DecidableEq ι]

def basis (a b c i : ι) (x y : ι→F) (j : ι) :=
  (if j=i then 1 else 0) - (if j=b then 1 else 0) -
    x i*((if j=a then 1 else 0)-(if j=b then 1 else 0)) -
    y i*((if j=c then 1 else 0)-(if j=b then 1 else 0))

variable [Fintype ι]
omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem basis_sum (a b c i : ι) (x y f : ι→F) :
    ∑ j,basis a b c i x y j * f j =
      f i-f b-x i*(f a-f b)-y i*(f c-f b) := by
  simp [basis,sub_mul,ite_mul,mul_sub,sum_sub_distrib]

omit [IsStrictOrderedRing F] in
theorem Wedge.relation (p : Wedge D q a b c x y) (i) :
    Depend D q (basis a b c i x y) := by
  refine ⟨fun j => ?_,?_,?_⟩
  · have h (k : ι) : (if j=k then (1:F) else 0)∈still D := by split <;> simp
    exact (still D).sub_mem ((still D).sub_mem
      ((still D).sub_mem (h i) (h b))
      ((still D).mul_mem (p.chart.da i) ((still D).sub_mem (h a) (h b))))
      ((still D).mul_mem (p.chart.db i) ((still D).sub_mem (h c) (h b)))
  · simpa using basis_sum a b c i x y (fun _ => 1)
  ext k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  rw [basis_sum]
  have e := congrFun (p.coords i) k
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e
  linear_combination e

end Chords
