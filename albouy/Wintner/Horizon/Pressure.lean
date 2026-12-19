module

public import Horizon.FifthPower

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "dp" => DualNumber ps
open TrivSqZeroExt

open scoped Classical
variable {m : Label → ℝ} {u b : Row Label ℝ} {n x y z : V ℝ}
  {A B : Kernel ℝ} {i j : Label} {g : Profile} {c k : ℝ}

lemma tension_fair (m : Label → ℝ) (u : Row Label ℝ) (g : Profile) (z y : V ℝ) :
    fair m (piece m u (tension m u z y) g) := by
  intro i j
  unfold piece
  rw [reverse_chart m u i j]
  split
  · simp only [tension,bias,pairs,jump]
    rw [len_sub (u i) (u j)]
    ring
  simp

lemma interaction_eq (m : Label → ℝ) (u : Row Label ℝ) (g : Profile) (z y : V ℝ)
    (i j : Label) (h : chart m u i j=g) :
    interaction m (piece m u (tension m u z y) g) z y (i,j)=
      m i * m j * (len (u j-u i))⁻¹^5 * (jump z i j)^2 * (jump y i j)^2 := by
  simp only [interaction,piece,h,ite_true,tension,bias,pairs]
  ring

lemma Marks.pressure (h : Marks m u x y z k) (ij : i<j) (a : mixed (chart m u i j)) :
    overlap m z (act (piece m u (tension m u z y) (chart m u i j)) y)<0 := by
  rw [overlap_act h.mass (tension_fair _ _ _ _ _),neg_lt_zero]
  refine Finset.sum_pos' ?_ ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij⟩,?_⟩
  · rintro ⟨l,o⟩ e
    by_cases w : chart m u l o=chart m u i j
    · rw [interaction_eq _ _ _ _ _ _ _ w]
      have c := h.mass l
      have d := h.mass o
      have e₁ := len_pos (sub_ne_zero.mpr (h.apart o l (Finset.mem_filter.mp e).2.ne'))
      positivity
    simp [interaction,piece,w]
  rw [interaction_eq _ _ _ _ _ _ _ rfl]
  obtain ⟨p,q⟩ := (h.straddle i j).mp a
  have c := h.mass i
  have d := h.mass j
  have e := len_pos (sub_ne_zero.mpr (h.apart j i ij.ne'))
  positivity

end Horizon
