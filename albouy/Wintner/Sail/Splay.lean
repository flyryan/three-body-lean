module

public import Sail.Motion

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}

open Chords
variable {a o c : ι}

/-- Tilt a one-dimensional terminal velocity diagram while retaining all
its longitudinal separations. -/
def splay (X Y : ι → ℝ) (r : ℝ) : Row ι ℝ :=
  fun i=> ![r*Y i,0,X i]
def transverse_start (X : ι → ℝ) : Row ι ℝ := fun i=> ![0,X i,0]

omit [Fintype ι] in
lemma apart (e : Function.Injective X) (Y : ι → ℝ) (r : ℝ) : Apart (splay X Y r) :=
  fun _ _ z h=>z (e (congrFun h 2))

omit [Fintype ι] in
lemma zero (X Y : ι → ℝ) : splay X Y 0=speed X := by
  funext i k
  fin_cases k <;> simp [splay,speed]

lemma select3 {o i : ι} (d : X i≠X o) (e : ¬∃ s : ℝ,Pulls m X s) :
    ∃ j,area o i j X (drive m X)≠0 := by
  by_contra! w
  apply e
  refine ⟨(drive m X i-drive m X o)/(X i-X o),fun j k=>?_⟩
  have h := sub_ne_zero.mpr d
  field_simp
  unfold Beam.area at w
  linear_combination w j-w k

lemma source {o i : ι} (k : Function.Injective X) (d : X i≠X o) (e : ¬∃ s : ℝ,Pulls m X s)
    (Y : ι → ℝ) : ∃ r : ℝ,0<r ∧ changes m (splay X Y r) X := by
  obtain ⟨j,h⟩ := select3 d e
  have g : Tendsto (splay X Y) (𝓝 (0:ℝ)) (𝓝 (speed X)) := by
    rw [←zero X Y]
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    fin_cases k <;> simp [splay]
    simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mul_const (Y i)
  have f := ((Four.smooth_force m (n:=1) (away_speed k)).continuousAt.tendsto).comp g
  have w (a : ι) : Tendsto (fun r=>sheet (grav m (splay X Y r)) X a)
      (𝓝 0) (𝓝 (drive m X a)) := by
    rw [←speed_force]
    have q := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp f a) 2
    refine q.congr (fun t => ?_)
    simp only [Function.comp_apply,force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Pi.sub_apply,sheet,grav]
    rfl
  have s : Tendsto (fun r=>area o i j X (sheet (grav m (splay X Y r)) X))
      (𝓝 0) (𝓝 (area o i j X (drive m X))) :=
    (((w j).sub (w o)).const_mul _).sub (((w i).sub (w o)).const_mul _)
  have z := s.eventually (isOpen_ne.mem_nhds h)
  obtain ⟨r,p,q⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)).and
    (z.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,p,_,_,_,q⟩

lemma swing_start (w : changes m (splay X Y r) X) :
    swing m (splay X Y r) (transverse_start X) := by
  refine ⟨![0,1,0],fun h=>one_ne_zero (congrFun h 1),?_,?_⟩
  · intro i j
    simp [splay]
  have z : angle (transverse_start X) ![0,1,0]=X := by
    funext i; simp [transverse_start,angle]
  rwa [z]

end Sail
