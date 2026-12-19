module

public import Tilt.Physical
public import Tilt.Mirror

/-! Continuity at the real time used to read out a germ. -/
@[expose] public section
noncomputable section
namespace Tilt
open Filter Set Topology
open scoped Matrix

variable {u : ℝ} {q v : ℝ → Q ℝ} {a b : ℝ → V ℝ}

theorem cont_dot (ca : ContinuousAt a u) (cb : ContinuousAt b u) :
    ContinuousAt (fun t => a t ⬝ᵥ b t) u := by
  simp only [Matrix.vec3_dotProduct]
  have d (i) := (continuousAt_pi.mp ca i).mul (continuousAt_pi.mp cb i)
  exact ((d 0).add (d 1)).add (d 2)

theorem cont_cross (ca : ContinuousAt a u) (cb : ContinuousAt b u) :
    ContinuousAt (fun t => (a t) ⨯₃ (b t)) u := by
  apply continuousAt_pi.mpr
  intro i
  have d (j k) := (continuousAt_pi.mp ca j).mul (continuousAt_pi.mp cb k)
  fin_cases i
  · exact (d 1 2).sub (d 2 1)
  · exact (d 2 0).sub (d 0 2)
  · exact (d 0 1).sub (d 1 0)

theorem cont_plane (c : ContinuousAt q u) : ContinuousAt (fun t => plane (q t)) u :=
  cont_cross (a:=fun t => q t 0-q t 2) (b:=fun t => q t 1-q t 2)
    ((continuousAt_pi.mp c 0).sub (continuousAt_pi.mp c 2))
    ((continuousAt_pi.mp c 1).sub (continuousAt_pi.mp c 2))

theorem cont_comp (c : ContinuousAt q u) (d : ContinuousAt a u) :
    ContinuousAt (fun t => comp (q t) (a t)) u :=
  continuousAt_pi.mpr fun i => cont_dot (continuousAt_pi.mp c i) d

theorem cont_aggregate (M : System) (c : ContinuousAt q u) :
    ContinuousAt (fun t => M.aggregate (q t)) u := by
  simp only [System.aggregate,Fin.sum_univ_three]
  have d (i) : ContinuousAt (fun t => (M.mass i:ℝ) • q t i) u :=
    (continuousAt_pi.mp c i).const_smul (M.mass i:ℝ)
  exact ((d 0).add (d 1)).add (d 2)

theorem cont_centered (M : System) (c : ContinuousAt q u) :
    ContinuousAt (fun t => M.centered (q t)) u := by
  have a := cont_aggregate M c
  apply continuousAt_pi.mpr
  intro i
  simp only [System.centered,System.center]
  exact (continuousAt_pi.mp c i).sub (a.const_smul ((M.total:ℝ)⁻¹))

theorem cont_angular (M : System) (cq : ContinuousAt q u) (cv : ContinuousAt v u) :
    ContinuousAt (fun t => M.angular (q t) (v t)) u :=
  cont_aggregate M (q:=fun t i => M.centered (q t) i ⨯₃ M.centered (v t) i)
    (continuousAt_pi.mpr fun i => cont_cross (continuousAt_pi.mp (cont_centered M cq) i)
      (continuousAt_pi.mp (cont_centered M cv) i))

theorem cont_move (s : Bool) (ca : ContinuousAt a u) (cb : ContinuousAt b u) (na : a u ≠ 0) :
    ContinuousAt (fun t => move (a t) s (b t)) u := by
  have h := cont_dot cb ca
  have k := cont_dot ca ca
  have g := (dot_pos na).ne'
  have m : ContinuousAt (fun t => mirror (a t) (b t)) u :=
    cb.sub (((continuousAt_const.mul h).div k g).smul ca)
  cases s
  · exact m.neg
  · exact m

end Tilt
