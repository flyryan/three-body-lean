module

public import Rotor.Offset

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

/-- Total angular momentum about the center of mass, expressed without
choosing a rest frame. The weights here are actual masses, with no factor G. -/
def weighted [Fintype ι] (m : ι → ℝ) (x : Four.Row ι ℝ) : V ℝ :=
  ∑ i, m i • x i

def angular [Fintype ι] (m : ι → ℝ) (x y : Four.Row ι ℝ) : V ℝ :=
  weighted m (fun i=>x i ⨯₃ y i) - (∑ i,m i)⁻¹ • (weighted m x ⨯₃ weighted m y)

def origin (o : ι) (x : Four.Row ι ℝ) : Four.Row ι ℝ := fun i=>x i-x o

lemma translation [Fintype ι] (hm : (∑ i, m i) ≠ 0) (o : ι) :
    angular m (origin o x) (origin o y) = angular m x y := by
  have shift (x : Four.Row ι ℝ) :
      weighted m (origin o x) = weighted m x - (∑ i, m i) • x o := by
    simp only [weighted,origin,smul_sub,Finset.sum_sub_distrib,Finset.sum_smul]
  have a : weighted m (fun i=>(origin o x i) ⨯₃ (origin o y i)) =
      weighted m (fun i=>x i ⨯₃ y i) - ((weighted m x) ⨯₃ y o) -
        (x o ⨯₃ weighted m y) + (∑ i,m i) • (x o ⨯₃ y o) := by
    simp only [weighted,origin,map_sub,LinearMap.sub_apply,smul_sub,Finset.sum_sub_distrib,
      map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,Finset.sum_smul]
    abel
  rw [angular,angular,a,shift,shift]
  simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_sub,
    inv_smul_smul₀ hm]
  abel

lemma four_sum [Fintype ι] {W : Type} [AddCommMonoid W] (e : Fin 4 ≃ ι) (g : ι → W) :
    ∑ i,g i=g (e 0)+g (e 1)+g (e 2)+g (e 3) := by
  rw [←e.sum_comp g,Fin.sum_univ_four]

lemma area_project (d X Y : V ℝ) (k : d ⬝ᵥ d = 1) :
    (X-(X ⬝ᵥ d) • d) ⨯₃ (Y-(Y ⬝ᵥ d) • d) = (d ⨯₃ X ⬝ᵥ Y) • d := by
  have a : d ⨯₃ (d ⨯₃ Y) = -(Y-(Y ⬝ᵥ d) • d) := by
    rw [cross_cross_eq_smul_sub_smul',k,one_smul,dotProduct_comm,neg_sub]
  have b : (X-(X ⬝ᵥ d) • d) ⬝ᵥ d = 0 := by
    rw [sub_dotProduct,smul_dotProduct,k,smul_eq_mul,mul_one,sub_self]
  have h : X ⬝ᵥ (d ⨯₃ Y) = -(d ⨯₃ X ⬝ᵥ Y) := by
    rw [triple_product_permutation X,triple_product_permutation d,
      ←cross_anticomm d X,dotProduct_neg,dotProduct_comm Y]
  have c:=cross_cross_eq_smul_sub_smul' (X-(X ⬝ᵥ d) • d) d (d ⨯₃ Y)
  rw [a,map_neg,sub_dotProduct,h,smul_dotProduct,dot_self_cross,smul_zero,sub_zero,
    dotProduct_comm d (X-(X ⬝ᵥ d) • d),b,zero_smul,sub_zero,neg_smul] at c
  exact neg_injective c

end Rotor
