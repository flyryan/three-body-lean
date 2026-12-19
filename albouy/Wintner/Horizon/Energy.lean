module

public import Horizon.Beam

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

def fair (m : Label → ℝ) (A : Kernel ℝ) :=
  ∀ i j, m i*A i j=m j*A j i

lemma grav_fair (m : Label → ℝ) (u : Row Label ℝ) : fair m (grav m u) := by
  intro i j
  unfold grav
  rw [len_sub (u i) (u j), mul_left_comm]

lemma reverse_chart (m : Label → ℝ) (u : Row Label ℝ) (i j : Label) :
    chart m u i j=chart m u j i := by
  unfold chart profile pairs
  rw [←neg_sub (u i) (u j),←neg_sub (force m u i) (force m u j)]
  simp only [neg_dotProduct,dotProduct_neg,neg_neg]

lemma group_fair (m : Label → ℝ) (u : Row Label ℝ) (g : Profile) :
    fair m (groupK m u g) := by
  intro i j
  unfold groupK
  rw [reverse_chart m u i j]
  split
  · exact grav_fair _ _ _ _
  · simp

lemma overlap_accel (p : ∀ i,0<m i) (x y : V ℝ) (A : Kernel ℝ) :
    overlap m x (act A y)=∑ i,m i*beam m x i*accel A y i := by
  have r (i : Label) : liftV (act A y) i=accel A y i-accel A y 0 := by
    cases i using Fin.cases
    · rw [sub_self];rfl
    · rfl
  unfold overlap
  have s (i : Label) : beam m (act A y) i=accel A y i-accel A y 0-
      (∑ j,m j*liftV (act A y) j)/(∑ j,m j) := by rw [beam,r i]
  simp only [s,mul_sub,sum_sub_distrib,←sum_mul,beam_center p,
    zero_mul,sub_zero]

def interaction (m : Label → ℝ) (A : Kernel ℝ) (x y : V ℝ) (p : Axis.Edge) :=
  m p.1*A p.1 p.2*jump x p.1 p.2*jump y p.1 p.2

lemma overlap_act (p : ∀ i,0<m i) (t : fair m A) (x y : V ℝ) :
    overlap m x (act A y)= -∑ e∈Axis.pairs, interaction m A x y e := by
  rw [overlap_accel p]
  let f (i j : Label) := m i*beam m x i*(A i j*jump y i j)
  simp only [accel,mul_sum]
  rw [Axis.pairs_sum f (by intro i;simp [f,jump]),←sum_neg_distrib]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  have v : jump y j i= -jump y i j := by unfold jump;ring
  simp only [f,v,interaction,←beam_gap m x]
  linear_combination -beam m x j * jump y i j * (t j i)

lemma fair_symm (p : ∀ i,0<m i) (t : fair m A) (x y : V ℝ) :
    overlap m x (act A y)=overlap m y (act A x) := by
  rw [overlap_act p t,overlap_act p t]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_right_comm _ _ _)

lemma perp (p : ∀ i,0<m i) (t : fair m A) (d : act A y=k • y) (x : V ℝ) :
    overlap m y (act A x-k • x)=0 := by
  rw [overlap_sub,fair_symm p t,d,overlap_mul,overlap_mul,overlap_symm,sub_self]

end Horizon
