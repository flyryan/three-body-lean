module

public import Horizon.Spectrum
public import Axis.PairSum
public import Axis.Mirrors

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

def beam (m : Label → ℝ) (x : V ℝ) (i : Label) :=
  liftV x i - (∑ j, m j * liftV x j)/(∑ j, m j)

lemma beam_gap (m : Label → ℝ) (x : V ℝ) (i j : Label) :
    beam m x j-beam m x i=jump x i j := by simp [beam,jump]

lemma beam_center (p : ∀ i, 0<m i) (x : V ℝ) :
    ∑ i,m i*beam m x i=0 := by
  have t : 0<∑ i,m i := sum_pos (fun i _ => p i) univ_nonempty
  simp only [beam,mul_sub,sum_sub_distrib,←sum_mul]
  rw [mul_div_cancel₀ _ t.ne',sub_self]

lemma beam_mul (m : Label → ℝ) (x : V ℝ) (k : ℝ) (i : Label) :
    beam m (k • x) i=k * beam m x i := by
  have h (j : Label) : liftV (k • x) j=k*liftV x j := by
    cases j using Fin.cases
    · change (0:ℝ)=k*0;ring
    · rfl
  simp only [beam,h,mul_left_comm (m _) k,←mul_sum]
  ring

lemma beam_sub (m : Label → ℝ) (x z : V ℝ) (i : Label) :
    beam m (x-z) i=beam m x i-beam m z i := by
  have h (j : Label) : liftV (x-z) j=liftV x j-liftV z j := by
    cases j using Fin.cases
    · change (0:ℝ)=0-0;ring
    · rfl
  simp only [beam,h,mul_sub,sum_sub_distrib]
  ring

lemma no_jump (p : ∀ i j,jump x i j=0) : x=0 := by
  funext i
  simpa [jump,liftV] using p 0 i.succ

lemma beam_square (p : ∀ i,0<m i) (a : x≠0) :
    0<∑ i,m i*beam m x i^2 := by
  obtain ⟨j,w⟩ : ∃ j, beam m x j≠0 := by
    by_contra! z
    exact a (no_jump (fun i j => by rw [←beam_gap m,z,z,sub_self]))
  exact sum_pos' (fun i _ => mul_nonneg (p i).le (sq_nonneg _)) ⟨j,mem_univ _,mul_pos
    (p j) (sq_pos_of_ne_zero w)⟩

def overlap (m : Label → ℝ) (x y : V ℝ) := ∑ i,m i*beam m x i*beam m y i

lemma overlap_symm (m : Label → ℝ) (x y : V ℝ) :
    overlap m x y = overlap m y x := by
  exact sum_congr rfl (fun i _ => mul_right_comm _ _ _)

lemma overlap_sub (m : Label → ℝ) (x y z : V ℝ) :
    overlap m x (y-z)=overlap m x y-overlap m x z := by
  simp [overlap,beam_sub,mul_sub,sum_sub_distrib]

lemma overlap_mul (m : Label → ℝ) (x y : V ℝ) (k : ℝ) :
    overlap m x (k • y)=k*overlap m x y := by
  simp only [overlap,beam_mul,mul_left_comm _ k,mul_sum]

end Horizon
