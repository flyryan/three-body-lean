module

public import Horizon.Kinematics
public import Horizon.Project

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

theorem Flat.push (h : Flat u) (s : ℝ) (m : Label → ℝ) :
    Flat (u + s • force m u) := by
  obtain ⟨n,d,e⟩ := h
  have en := along_force (row_eq.mp (row_iff.mpr e)) m
  exact ⟨n,d,fun i j => by
    simp only [Pi.add_apply,Pi.smul_apply,sub_dotProduct,add_dotProduct,smul_dotProduct,
      en,smul_zero,add_zero]
    exact sub_dotProduct _ _ _ |>.symm.trans (e i j)⟩

theorem Flat.cancel (h : Flat u) (x y z : V ℝ) (m : Label → ℝ) :
    tri (row (force m u) x) (row u y) (row u z) +
    tri (row u x) (row (force m u) y) (row u z) +
    tri (row u x) (row u y) (row (force m u) z) = 0 := by
  let j := fun s : ℝ => u + s • force m u
  have d : HasDerivAt j (force m u) 0 := by
    simpa [j] using ((hasDerivAt_id' (0:ℝ)).smul_const (force m u)).const_add u
  have t := zero_d (tri_d (row_d d x) (row_d d y) (row_d d z))
    (Eventually.of_forall (fun s => (h.push s m).vanish x y z))
  simpa only [j,zero_smul,add_zero] using t

def drift (p v : Row Label ℝ) (x y z : V ℝ) :=
  cd (row p x) (row p y) (row p z) (row v x) (row v y) (row v z)

theorem drift_vanish {t : ℝ} (run : Four.Physical m I q v) (tI : t ∈ I)
    (h : ∀ᶠ s in 𝓝 t, Flat (q s)) (x y z : V ℝ) :
    drift (q t) (v t) x y z=0 := by
  have d := row_d (run.first t tI)
  have a := row_d (run.second t tI)
  have k := zero_dd (tri_d_two (f:=fun u => row (q u) x) (g:=fun u => row (q u) y)
    (h:=fun u => row (q u) z) (F:=fun u => row (v u) x) (G:=fun u => row (v u) y)
    (H:=fun u => row (v u) z) (d x) (d y) (d z) (a x) (a y) (a z))
    (h.mono (fun _ w => w.vanish x y z))
    ((run.open_time.eventually_mem tI).mono fun s w =>
      tri_d (row_d (run.first s w) x) (row_d (run.first s w) y) (row_d (run.first s w) z))
  rw [dd, (h.self_of_nhds.cancel x y z m), zero_add] at k
  exact (mul_eq_zero.mp k).resolve_left two_ne_zero

end Horizon
