module

public import Beam.Bend

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}

open scoped Classical
def slopes (k : ι → ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun z : ι × ι => k z.1 z.2)

def group (m : ι → ℝ) (u : Row ι ℝ) (k : ι → ι → ℝ) (d : ℝ) (f : ι → ℝ) (i : ι) :=
  ∑ j, if k i j = d then interaction m u f i j else 0

lemma mem (k : ι → ι → ℝ) (i j : ι) : k i j ∈ slopes k :=
  Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

lemma recover (m : ι → ℝ) (u : Row ι ℝ) (k : ι → ι → ℝ) (f : ι → ℝ) (i : ι) :
    bend m u k f i = ∑ d∈slopes k, inverse d^3 * pc (group m u k d f i) := by
  simp only [bend, group, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s:=slopes k)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem _ (mem k i j)]
  · simp [mul_comm]
  intro d _ e
  simp [Ne.symm e]

lemma unfold_cut (σ : Label → ι) (m : ι → ℝ) (u : Row ι ℝ) (k : ι → ι → ℝ) (f : ι → ℝ) :
    cut σ (bend m u k f) = ∑ d∈slopes k, inverse d^3 • constV (cut σ (group m u k d f)) := by
  funext i
  simp only [cut,recover,Finset.sum_apply,constV,Pi.smul_apply,smul_eq_mul,map_sub,mul_sub,
    Finset.sum_sub_distrib]

lemma grouped (σ : Label → ι) (m : ι → ℝ) (u : Row ι ℝ) (k : ι → ι → ℝ) (f : ι → ℝ)
    (x y : V ℝ) :
    tri (cut σ (bend m u k f)) (constV x) (constV y) =
      ∑ d∈slopes k, inverse d^3 * pc (tri (cut σ (group m u k d f)) x y) := by
  rw [unfold_cut,tri,sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [←const_tri,tri,smul_dotProduct,smul_eq_mul]

end Beam
