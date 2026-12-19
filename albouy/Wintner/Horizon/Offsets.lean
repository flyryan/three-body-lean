module

public import Horizon.NoSilence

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

include d
lemma scalar_zero (a : row b x-row (alter σ x e b) x=c • row u y) : c=0 := by
  obtain ⟨l,h⟩ := scaled_profile m w.frame ((row_less _ _ _).trans a)
    ((row_less _ _ _).trans (w.vertical_plane d))
    ((row_less _ _ _).trans (sub_eq_zero.mpr w.along_n.symm))
  have f := w.obstruction d a d.surge_pair d.surge_rate_pair
  rw [l,h,act_kernel,act_kernel,tri_mul₃,tri_mul₃,mul_left_comm,←mul_add] at f
  by_contra cn
  have k₁ : (3 : PowerSeries ℝ)≠0 := by
    rw [←map_ofNat (PowerSeries.C (R:=ℝ))]
    exact (map_ne_zero_iff _ PowerSeries.C_injective).mpr (by norm_num)
  exact (w.marks d.first.run.mass d.first.away).no_silence d.first.safe w.independent
    ((mul_eq_zero.mp f).resolve_left (mul_ne_zero (neg_ne_zero.mpr k₁)
      ((map_ne_zero_iff _ PowerSeries.C_injective).mpr cn)))

theorem offsets : Linked σ x e b := by
  obtain ⟨c,a⟩ := w.crossed
  have v₀ := w.scalar_zero d a
  rw [v₀,zero_smul,sub_eq_zero,alter,recast_image (alone w.frame.fn e)] at a
  have v₁ := w.vertical_plane d
  rw [sub_eq_zero,w.along_y,recast_neg] at v₁
  apply Horizon.linked w.frame a.symm
  · exact neg_eq_iff_eq_neg.mp v₁.symm
  rw [w.offset,recast_mul,w.pattern.equal.2.1,smul_neg]
end Arrangement

end Horizon
