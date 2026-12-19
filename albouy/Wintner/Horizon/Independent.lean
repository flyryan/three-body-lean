module

public import Horizon.MassAngle
public import Tilt.Tick

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

section
variable {F : Type} [Field F] (φ : ℝ →+* F) (c : Label→F)
def moment (v : V ℝ) := ∑ i, c i * φ (liftV v i)

lemma moment_center (v : V ℝ) (m : Label→ℝ) (d : ∑ i,c i=0) :
    ∑ i,c i*φ (beam m v i)=moment φ c v := by
  simp only [beam,map_sub,mul_sub,sum_sub_distrib,←sum_mul,d,zero_mul,sub_zero,moment]

lemma moment_add (v w : V ℝ) : moment φ c (v+w)=moment φ c v+moment φ c w := by
  have l (i : Label) : liftV (v+w) i=liftV v i+liftV w i := by
    cases i using Fin.cases
    · change (0:ℝ)=0+0;ring
    · rfl
  simp only [moment,l,map_add,mul_add,sum_add_distrib]

lemma moment_mul (r : ℝ) (v : V ℝ) : moment φ c (r • v)=φ r*moment φ c v := by
  have l (i : Label) : liftV (r • v) i=r * liftV v i := by
    cases i using Fin.cases
    · change (0:ℝ)=r*0;ring
    · rfl
  simp only [moment,l,map_mul,mul_left_comm (c _) (φ r),←mul_sum]

lemma independent (p : tri x y z≠0) (d : ∑ i,c i=0)
    (a : moment φ c x=0) (b : moment φ c y=0) (w : moment φ c z=0) :
    ∀ i,c i=0 := by
  have f (v : V ℝ) : moment φ c v=0 := by
    have k := congrArg (moment φ c) (cram x y z v)
    rw [moment_mul,moment_add,moment_add,moment_mul,moment_mul,moment_mul,
      a,b,w,mul_zero,mul_zero,mul_zero,zero_add,zero_add] at k
    exact (mul_eq_zero.mp k).resolve_left ((map_ne_zero_iff φ φ.injective).mpr p)
  have l (i : Fin 3) : c i.succ=0 := by
    have g := f (fun j => if j=i then 1 else 0)
    rw [moment,Fin.sum_univ_succ] at g
    simpa [liftV] using g
  intro i
  cases i using Fin.cases with
  | zero => rw [Fin.sum_univ_succ] at d;simpa [l] using d
  | succ i => exact l i
end

end Horizon
