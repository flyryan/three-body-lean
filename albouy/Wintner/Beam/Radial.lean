module

public import Beam.Rows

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

/-- Forces and velocities at the labels of every relative pair are parallel.
This also makes sense on a central velocity diagram. -/
def Aligned (m : ι → ℝ) (u : Row ι ℝ) (k : ι → ι → ℝ) : Prop :=
  ∀ i j,force m u j-force m u i=k i j • (u j-u i)

def inverse (r : ℝ) := invr (-r,r^2)
def factor (r : ℝ) := 1-px*pc r

lemma radial_shape {x : V ℝ} (e : x≠0) (r : ℝ) :
    profile x (r • x)=(-r,r^2) := by
  simp only [profile,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  have d := (dot_pos e).ne'
  apply Prod.ext <;> dsimp <;> field_simp

lemma reciprocal (r : ℝ) {d : ps} (a : Branch (-r,r^2) d (inverse r)) :
    factor r * inverse r=1 := by
  have k : factor r ^ 2 = d^2 := by
    rw [a.square]
    simp only [factor,poly,map_pow,map_neg]
    ring
  have e := sq_eq_sq_iff_eq_or_eq_neg.mp k
  rw [e.resolve_right (fun l => by
    have t := congrArg PowerSeries.constantCoeff l
    simp [factor,a.initial] at t
    norm_num at t), a.inverse]

lemma pair_lead (s : Separate m I q v u) (i j : ι) :
    Leads (fun t => atScale q t j-atScale q t i)
      (ribbon (u j-u i) (force m u j-force m u i)) := by
  have z := (lead_vector s j).offset (lead_vector s i)
  convert z using 1
  funext l
  simp [ribbon,constV]
  ring

variable {k : ι → ι → ℝ}

lemma inv_head (s : Separate m I q v u) (a : Aligned m u k) (i j : ι) :
    Head (fun t => (len (atScale q t j-atScale q t i))⁻¹)
      (pc (len (u j-u i))⁻¹ * inverse (k i j)) := by
  by_cases e : j=i
  · subst j
    have d : len (0:V ℝ)=0 := by simp [len,root_real]
    simpa only [sub_self,d,inv_zero,map_zero,zero_mul] using head_const 0
  have d := sub_ne_zero.mpr (s.away j i e)
  have h := (norm_branch (pair_lead s i j) d).2
  rwa [a i j,radial_shape d] at h

lemma inv_mul (s : Separate m I q v u) (a : Aligned m u k) {i j : ι} (e : j ≠ i) :
    factor (k i j) * inverse (k i j)=1 := by
  have d := sub_ne_zero.mpr (s.away j i e)
  have h := (norm_branch (pair_lead s i j) d).1
  rw [a i j,radial_shape d] at h
  exact reciprocal _ h

lemma reciprocal_all (r : ℝ) : factor r * inverse r=1 := by
  have h := ((head_const 1).sub (head_log.mul (head_const r))).pow 2
  have w : (pc 1 - px * pc r)^2=poly (-r,r^2) := by
    simp only [map_one,poly,map_pow,map_neg]
    ring
  rw [w] at h
  exact reciprocal _ (normalized h).1

end Beam
