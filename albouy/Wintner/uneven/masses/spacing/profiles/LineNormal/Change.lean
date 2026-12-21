module

public import LineNormal.Orient
public import Horizon.Unique

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


/-- A change of length, time origin and inertial coordinates.
The time unit is the cube of the square root of the length unit. -/
structure Shift where
  c : ℝ
  pos : 0<c
  R : V ℝ →L[ℝ] V ℝ
  rigid : ∀ w, len (R w)=len w
  delay : ℝ
  base : V ℝ
  drift : V ℝ

namespace Shift

variable (S : Shift)

def atDate (t : ℝ) := (t+S.delay)/S.c^3

def send (r : ℝ) (a : V ℝ) (U : Row Label ℝ) : Row Label ℝ :=
  fun i=>r • S.R (U i) + a

lemma apart (d : Four.Apart U) {r : ℝ} (a : V ℝ) (p : 0<r) :
    Four.Apart (S.send r a U) := by
  intro i j n e
  have t:=sub_ne_zero.mpr (d i j n)
  have l:=congrArg len (sub_eq_zero.mpr e)
  rw [send,send,add_sub_add_right_eq_sub,←smul_sub,←map_sub,norm_scale _ p,S.rigid] at l
  have z : len (0:V ℝ)=0:=by simp [len,root_real]
  exact (mul_pos p (len_pos t)).ne' (l.trans z)

lemma forces {r : ℝ} (a : V ℝ) (p : 0<r) :
    Four.force m (S.send r a U)=fun i=>(r⁻¹)^2 • S.R (Four.force m U i) := by
  funext i
  simp only [Four.force,send,add_sub_add_right_eq_sub,←smul_sub,←map_sub,norm_scale _ p,
    S.rigid,map_sum,map_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [smul_smul,smul_smul]
  congr 1
  rw [mul_inv_rev]
  field_simp

def posAt (Q : ℝ→Row Label ℝ) (t : ℝ) :=
  S.send (S.c^2) (S.base+t • S.drift) (Q (S.atDate t))

def velAt (V₀ : ℝ→Row Label ℝ) (t : ℝ) :=
  S.send S.c⁻¹ S.drift (V₀ (S.atDate t))

def vel (U : Row Label ℝ) := S.send S.c⁻¹ S.drift U

lemma later : Tendsto S.atDate atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b*S.c^3-S.delay)] with t h
  exact (le_div_iff₀ (pow_pos S.pos 3)).mpr (by linarith)

lemma dtime (t : ℝ) : HasDerivAt S.atDate (S.c^3)⁻¹ t := by
  unfold atDate
  simpa only [one_div] using (((hasDerivAt_id' t).add_const S.delay).div_const (S.c^3))

end Shift

end LineNormal
