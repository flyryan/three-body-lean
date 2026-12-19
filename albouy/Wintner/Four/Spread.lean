module

public import Four.Isolated
public import Four.Labels

/-! Independent triangles and the unique affine relation on four labels. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F ι : Type} [Field F] {D : Derivation ℤ F F} {x y : V F}
  {a b c : ι → F} {q : Row ι F} {i j : ι}

def Wide (q : Row ι F) := ∃ i j k, (q j-q i) ⨯₃ (q k-q i) ≠ 0

theorem Leaves.wide (u : Leaves D q) : Wide q := by
  obtain ⟨i,j,k,l,h⟩ := u
  exact ⟨i,j,k,fun e => h (by rw [e,zero_dotProduct])⟩

theorem Wide.third [LinearOrder F] [IsStrictOrderedRing F]
    (w : Wide q) (ne : q j ≠ q i) :
    ∃ k, (q j-q i) ⨯₃ (q k-q i) ≠ 0 := by
  obtain ⟨r,s,t,h⟩ := w
  by_contra! g
  let X := q j-q i
  have hn := (dot_pos (show X ≠ 0 from sub_ne_zero.mpr ne)).ne'
  have f (u : ι) : ∃ d : F, q u-q i = d • X :=
    ⟨_, by
      have a := congrArg (fun v => (X ⬝ᵥ X)⁻¹ • v) (dot_parallel (g u))
      rw [show q j - q i = X from rfl,inv_smul_smul₀ hn,smul_smul] at a
      exact a⟩
  obtain ⟨a,e⟩ := f r
  obtain ⟨b,f'⟩ := f s
  obtain ⟨c,g'⟩ := f t
  apply h
  rw [←sub_sub_sub_cancel_right (q s) (q r) (q i),
    ←sub_sub_sub_cancel_right (q t) (q r) (q i),e,f',g',←sub_smul,←sub_smul,
    map_smul,map_smul,LinearMap.smul_apply,cross_self,smul_zero,smul_zero]

theorem Depend.relative [Fintype ι] (g : Depend D q c) (i : ι) :
    ∑ j, c j • (q j - q i) = 0 := by
  simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,g.combine,g.balance,zero_smul,sub_zero]

theorem Depend.relative_coord [Fintype ι] (g : Depend D q c) (s : Chart D q x y a b) (i : ι) :
    ∑ j, c j * (b j-b i) = 0 := by
  have h := g.relative i
  simp only [s.repr,smul_add,smul_smul,Finset.sum_add_distrib,←Finset.sum_smul] at h
  exact (independent s.free h).2

end Four
