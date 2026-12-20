module

public import EqualStep.Centered
public import Beam.Motion

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {s A ℓ a : ℝ} {P L N : Label→ps} {J : Label→Label→ps}


variable {π : Equiv.Perm Four.Label}

lemma add_ends (h : Chords.Central π m u) (i : Four.Label) :
    u (π i)+u i=u (π 0)+u 0 := by
  rw [show u (π i) = _ from sub_eq_iff_eq_add.mp (h i),
    show u (π 0) = _ from sub_eq_iff_eq_add.mp (h 0)]
  abel

lemma tracks {b₀ : Four.Label→ℝ} (p : Separate m I q v u)
    (h : ∀ t∈I, Chords.Central π b₀ (q t)) (i : Four.Label) :
    u (π i)+u i=u (π 0)+u 0 := by
  have f:=tendsto_pi_nhds.mp p.limit
  refine tendsto_nhds_unique_of_eventuallyEq ((f (π i)).add (f i)) ((f (π 0)).add (f 0)) ?_
  filter_upwards [p.late] with t ht
  simp only [atScale,Pi.smul_apply,←smul_add,add_ends (h t ht) i]

lemma Spaced.actual (w : Spaced u) (d : Apart u)
    (f : ∀ i, u (π i)+u i=u (π 0)+u 0) : π=flip := by
  have h (i : Four.Label) : idx (π i)+idx i=idx (π 0) := by
    have o : (idx (π i)+idx i-idx (π 0)) • (u 1-u 0)=0 := by
      rw [sub_smul,add_smul,←w,←w,←w,sub_add_sub_comm,f]
      abel
    exact sub_eq_zero.mp ((smul_eq_zero.mp o).resolve_right
      (sub_ne_zero.mpr (d 1 0 (by decide))))
  have y : idx (π 0)=3 := by
    have l:=h 3
    have e (i : Four.Label) : 0 ≤ idx i ∧ idx i≤3 := by
      fin_cases i <;> norm_num [idx]
    have a : idx 3=3 := by norm_num [idx]
    linarith [(e (π 0)).2,(e (π 3)).1]
  ext i
  have b : idx (π i)=idx (flip i) := by linarith [h i,reflect i]
  unfold idx at b
  exact_mod_cast b

lemma from_center (h : Chords.Central flip m u) : Echoes u := by
  have a:=add_ends h 2
  change u 1+u 2=u 3+u 0 at a
  unfold Echoes
  rw [eq_sub_of_add_eq a.symm]
  abel

end EqualStep
