module

public import Beam.Project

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
open Chords Finset
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}

variable {a o c : ι}

omit [Fintype ι] in
lemma away_speed (h : Function.Injective X) : Apart (speed X) :=
  fun _ _ e k => e (h (congrFun k 2))

omit [Fintype ι] in
lemma straight_speed (X : ι → ℝ) : Straight (speed X) := by
  refine ⟨![0,0,1],fun e=>one_ne_zero (congrFun e 2),fun i j=>⟨X i-X j,?_⟩⟩
  funext k
  fin_cases k <;> simp [speed]

omit [Fintype ι] in
lemma length_speed (X : ι → ℝ) (i j : ι) :
    len (speed X j-speed X i)=|X j-X i| := by
  let a : V ℝ := ![0,0,1]
  have w : speed X j-speed X i=(X j-X i) • a := by
    funext k
    fin_cases k <;> simp [a,speed]
  rw [w,scaled_len,show len a=1 by simp [len,a,root_real],mul_one]

lemma speed_force (m X : ι → ℝ) (i : ι) :
    force m (speed X) i 2=drive m X i := by
  rw [force,drive,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [length_speed,kick]
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,speed,Matrix.cons_val]
  ring

lemma free (h : ¬∃ r : ℝ,Pulls m X r) : Independent m (speed X) := by
  rintro ⟨r,w⟩
  apply h
  refine ⟨r,fun i j=>?_⟩
  have d := congrFun (w j i) 2
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,speed_force] at d
  exact d

omit [Fintype ι] in
lemma launch_model (p : Design m X Y a o c) (t : ℝ) :
    Model (speed (cast X Y t)) a o c X Y := by
  obtain ⟨ax,ay,bx,by0,cx,cy⟩ := p.normalized
  intro i
  ext j
  fin_cases j <;> simp [speed,cast,ax,ay,bx,by0,cx,cy]
  ring

end Beam
