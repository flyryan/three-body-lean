module

public import Horizon.Expect
public import Horizon.Isolate

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

open scoped Classical
def catalog (m : Label → ℝ) (u : Row Label ℝ) : Finset Profile :=
  Finset.univ.image (fun z : Label × Label => chart m u z.1 z.2)

lemma listed (m : Label → ℝ) (u : Row Label ℝ) (i j : Label) :
    chart m u i j∈catalog m u :=
  Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

lemma Separate.safe (s : Separate m I q v u) :
    ∀ g∈catalog m u, Branch g (denom g) (invr g) := by
  intro g hg
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hg
  exact (s.expect i j).1

def groupK (m : Label → ℝ) (u : Row Label ℝ) (g : Profile) : Kernel ℝ :=
  fun i j => if chart m u i j=g then grav m u i j else 0

def collection (m : Label → ℝ) (u : Row Label ℝ) (f : Profile → ps) : Kernel ps :=
  fun i j => pc (grav m u i j)*f (chart m u i j)

lemma cast_jump (x : V ℝ) (i j : Label) : jump (constV x) i j=pc (jump x i j) := by
  have e (k : Label) : liftV (constV x) k=pc (liftV x k) := by
    cases k using Fin.cases
    · change 0=pc 0;rw [map_zero]
    rfl
  rw [jump,jump,e,e,map_sub]

lemma decompose (m : Label → ℝ) (u : Row Label ℝ) (x : V ℝ) (f : Profile → ps) :
    act (collection m u f) (constV x)=
      ∑ g∈catalog m u, f g • constV (act (groupK m u g) x) := by
  have d (i : Label) : accel (collection m u f) (constV x) i =
      ∑ g∈catalog m u, f g * pc (accel (groupK m u g) x i) := by
    simp only [accel,map_sum,Finset.mul_sum]
    rw [Finset.sum_comm (s:=catalog m u)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single_of_mem _ (listed m u i j)]
    · simp only [groupK,collection,ite_true,cast_jump,map_mul]
      ring
    intro z _ e
    simp [groupK,Ne.symm e]
  ext i
  simp only [Finset.sum_apply,act,Pi.smul_apply,smul_eq_mul,constV,
    map_sub,mul_sub,Finset.sum_sub_distrib,d]

lemma decompose_det (m : Label → ℝ) (u : Row Label ℝ) (x y z : V ℝ) (f : Profile → ps) :
    tri (constV x) (constV y) (act (collection m u f) (constV z)) =
      ∑ g∈catalog m u, f g * pc (tri x y (act (groupK m u g) z)) := by
  rw [decompose,cycle,cycle,tri,sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [←const_tri,cycle (constV x),cycle (constV y),tri,smul_dotProduct,smul_eq_mul]

end Horizon
