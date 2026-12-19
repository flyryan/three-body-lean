module

public import Four.Chart

/-! Constant affine dependencies on the positions also hold on the accelerations. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F ι : Type} [Field F] {D : Derivation ℤ F F}
    {x y : V F} {a b c m : ι → F} {q : Row ι F}
    [Fintype ι]

structure Depend (D : Derivation ℤ F F) (q : Row ι F) (c : ι → F) : Prop where
  fixed : ∀ i, c i ∈ still D
  balance : ∑ i, c i = 0
  combine : ∑ i, c i • q i = 0

theorem diff_sum (D : Derivation ℤ F F) (q : Row ι F) :
    diffV D (∑ i, q i) = ∑ i, diffV D (q i) := by
  ext j
  simp only [diffV_apply,Finset.sum_apply,map_sum]

theorem diff_linear (fixed : ∀ i, c i ∈ still D) (g : ∑ i, c i • q i = 0) :
    ∑ i, c i • diffV D (q i) = 0 := by
  have h := congrArg (diffV D) g
  have hz : diffV D 0 = 0 := funext fun _ => map_zero D
  simp only [diff_sum,diffV_mul,fun i => (still_iff D).mp (fixed i),zero_smul,add_zero,hz] at h
  exact h

variable [LinearOrder F] [IsStrictOrderedRing F] [Roots F]

def rate (m c : ι → F) (q : Row ι F) (p : ι × ι) :=
  c p.1 * m p.2 * (len (q p.2-q p.1))⁻¹^3

omit [IsStrictOrderedRing F] in
theorem Depend.rate_sum (g : Depend D q c) (s : Flow D q m) :
    ∑ p : ι × ι, rate m c q p • (q p.2-q p.1) = 0 := by
  have h := diff_linear g.fixed (diff_linear g.fixed g.combine)
  simp only [s.newton,force,Finset.smul_sum,smul_smul,←mul_assoc] at h
  rw [Fintype.sum_prod_type]
  exact h

def gap (a : ι → F) (p : ι × ι) := a p.2-a p.1

omit [IsStrictOrderedRing F] in
theorem Depend.scalar (g : Depend D q c) (s : Flow D q m) (t : Chart D q x y a b) (d : F) :
    ∑ p : ι × ι, c p.1 * m p.2 * (gap a p-d*gap b p) *
      (len (q p.2 - q p.1) / len x)⁻¹ ^ 3 = 0 := by
  have h := g.rate_sum s
  simp only [t.repr,smul_add,smul_smul,Finset.sum_add_distrib,←Finset.sum_smul] at h
  obtain ⟨h₁,h₂⟩ := independent t.free h
  rw [← show (∑ p : ι × ι, rate m c q p * (a p.2 - a p.1)) * len x ^ 3 -
    (∑ p : ι × ι, rate m c q p * (b p.2 - b p.1)) * (len x ^ 3 * d) = 0 by
      rw [h₁,h₂,zero_mul,zero_mul,sub_zero]]
  rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inv_div]
  simp only [rate,gap,div_eq_mul_inv]
  ring

theorem Depend.separate (g : Depend D q c) (s : Flow D q m) (t : Chart D q x y a b)
    (h : D (Bcoef x y) ≠ 0 ∨ D (Ccoef x y) ≠ 0) :
    ∑ p : ι × ι, (if gap b p = 0 then c p.1*m p.2*gap a p *
       (len (q p.2 - q p.1) / len x)⁻¹ ^ 3 else 0) = 0 :=
  select_direction h (fun _ => (still D).sub_mem (t.da _) (t.da _))
    (fun _ => (still D).sub_mem (t.db _) (t.db _))
    (fun _ => (still D).mul_mem (g.fixed _) (s.fixed _)) (fun _ => t.square _ _) (g.scalar s t)

end Four
