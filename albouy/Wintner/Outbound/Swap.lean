module

public import Outbound.Separate
public import Horizon.History

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
variable {m : Label → ℝ} {u b : Row Label ℝ} {q v : ℝ → Row Label ℝ}
  {a t : ℝ} {I : Set ℝ} {n : V ℝ}

def auxiliary (m : Label → ℝ) (u : Row Label ℝ) (x y : V ℝ) : Row Label ℝ :=
  fun i => ![u i ⬝ᵥ x,u i ⬝ᵥ y,force m u i ⬝ᵥ x]

lemma check_auxiliary (m : Label → ℝ) (u : Row Label ℝ) (x y : V ℝ) :
    tri (row u x) (row u y) (row (force m u) x)=(base (auxiliary m u x y)).det := by
  rw [tri,triple_product_eq_det,←Matrix.det_transpose (base _)]
  apply congrArg Matrix.det
  ext i j
  fin_cases i
  · exact row_entry' _ _ _
  · exact row_entry' _ _ _
  exact row_entry' _ _ _

lemma reforce (m : Label → ℝ) (u : Row Label ℝ) (σ : Equiv.Perm Label) :
    force m (u ∘ σ)=force (m ∘ σ.symm) u ∘ σ := by
  funext i
  simp only [force,Function.comp_apply]
  symm
  rw [←Equiv.sum_comp σ]
  simp only [Equiv.symm_apply_apply]

lemma change_labels {σ : Equiv.Perm Label} (a : Changes (m ∘ σ.symm) u) :
    Changes m (u ∘ σ) := by
  obtain ⟨x,y,d⟩ := a
  refine ⟨x,y,?_⟩
  rw [check_auxiliary] at d ⊢
  have h : auxiliary m (u ∘ σ) x y=auxiliary (m ∘ σ.symm) u x y ∘ σ := by
    unfold auxiliary
    rw [reforce];rfl
  rw [h]
  intro f
  obtain ⟨n,v,t⟩ := flat_iff.mpr f
  refine d (flat_iff.mp ⟨n,v,fun i j=>?_⟩)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using t (σ.symm i) (σ.symm j)

lemma necessary (s : Separate m I q v u) (g : Gives m q u b) (p : Plane I q) :
    ∃ n : V ℝ,n≠0 ∧ row u n=0 ∧ row b n=0 := by
  obtain ⟨x,w,t⟩ := p
  have z {r : ℝ → Row Label ℝ} {l : Row Label ℝ}
      (f : Tendsto r atTop (𝓝 l))
      (e : ∀ t∈I,∀ i j,(r t i-r t j) ⬝ᵥ x=0) : row l x=0 := by
    apply row_iff.mpr
    intro i j
    have m := (tendsto_pi_nhds.mp f i).sub (tendsto_pi_nhds.mp f j)
    have c : Continuous (fun y : V ℝ=>y ⬝ᵥ x) := by simp only [Matrix.vec3_dotProduct]; fun_prop
    exact tendsto_nhds_unique ((c.tendsto _).comp m)
      (tendsto_const_nhds.congr' (s.late.mono fun t h => (e t h i j).symm))
  have a : row u x=0 := by
    apply z s.limit
    intro k e i j
    rw [atScale,Pi.smul_apply,Pi.smul_apply,←smul_sub,smul_dotProduct,t k e,smul_zero]
  refine ⟨x,w,a,z g.tend ?_⟩
  intro k e i j
  rw [corrected,Pi.add_apply,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,add_sub_add_comm,sub_sub_sub_comm,
    ←smul_sub,←smul_sub,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,t k e,
    row_iff.mp a,row_iff.mp (normal_at m a),smul_zero,smul_zero,sub_zero,add_zero]

end Outbound
