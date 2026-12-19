module

public import Horizon.Skew

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

variable {σ : Equiv.Perm Label} {e : Bool} {c r : ℝ} {n : V ℝ} {b : Row Label ℝ}
variable {I : Set ℝ} {q v : ℝ → Row Label ℝ}

variable {q' v' : ℝ → Row Label ℝ}
namespace Arrangement
variable (w : Arrangement m u b x y n r k σ e)
  (d : Duo m I q v q' v' u b (alter σ x e b))
include w

lemma lift_normal : row u (r⁻¹ • n)=0 ∧ row b (r⁻¹ • n)=row u y ∧
    ∀ i,alter σ x e b i ⬝ᵥ (r⁻¹ • n)=b i ⬝ᵥ (r⁻¹ • n) := by
  refine ⟨?_,?_,fun i=>?_⟩
  · rw [row_scale,w.normal,smul_zero]
  · rw [row_scale,w.offset,smul_smul,inv_mul_cancel₀ w.ratio.ne',one_smul]
  rw [dotProduct_smul,dotProduct_smul,w.vertical]

include d
lemma vertical_plane : row b y-row (alter σ x e b) y=0 := by
  obtain ⟨a,h,t⟩ := w.lift_normal
  obtain ⟨c,z⟩ := d.position_constraint a t h w.eigen w.independent
  rw [w.along_y] at z ⊢
  exact w.pattern.choice.lock w.pattern.equal.2.1 z

lemma obstruction (f : row b x-row (alter σ x e b) x=c • row u y)
    {D E U W : Kernel (PowerSeries ℝ)}
    (kd : PairK (fun t=>grav m (atScale q t)) (fun t=>grav m (atScale q' t)) (twinK D U))
    (ke : PairK (fun t=>rate m (atScale q t) (v t)) (fun t=>rate m (atScale q' t) (v' t))
      (twinK E W)) :
    4*tri (constV (row u x)) (constV (row u y)) (act U (constV (row u y)))+
    tri (ribbon (row u x) (row (force m u) x)) (constV (row u y))
      (act W (constV (row u y)))=0 := by
  obtain ⟨a,h,t⟩ := w.lift_normal
  exact d.force_constraint a t h w.eigen (w.vertical_plane d) f kd ke
end Arrangement

end Horizon
