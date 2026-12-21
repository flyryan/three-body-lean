module

public import LinePath.Forces

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
variable {μ : Vec ℝ} {x y l a b δ t p g r : ℝ}
local notation "J₀" => (sites x y)
local notation "D₀" => (EqualStep.shape 1 t)
local notation "M₀" => (gravity μ J₀)
local notation "H₀" => (pair μ J₀)

def rejectsTilt (v : Table ℝ) :=
  pivot v≠0 ∧ sweep v 7 1 (pitch v)≠0 ∧ residualTilt embed v≠0

def rejectsFlat (v : Table ℝ) :=
  sweep v 8 2 (fun _=>0)≠0 ∧ residualFlat embed v≠0

def lowPitch (μ : Vec ℝ) (x y t : ℝ) :=
  let X:=sites x y
  let T:=EqualStep.shape 1 t
  (-4)*knot X T (pair μ X)/bend X T (gravity μ X)

lemma dismiss_tilt (i : 2<x) (j : x<y) (bal : Balanced μ x y l)
    (f : Family μ x y l a b 1 t p g) (hb : b≠0)
    (ok : bend J₀ D₀ M₀=0 → knot J₀ D₀ H₀≠0 ∧
      rejectsTilt (rates (ledger μ x y l (1/2) t 0))) : False := by
  obtain ⟨e,v,-⟩:=f.low bal
  have h:=(mul_eq_zero.mp e).resolve_left hb
  obtain ⟨u,r,s,w⟩:=ok h
  rw [h,mul_zero,zero_div,add_zero] at v
  have q:=(mul_eq_zero.mp v).resolve_right u
  have t₁ : b=1/2:=by nlinarith [f.sign]
  subst b
  exact w (tilt (tilt_frame i j bal h) (from_motion f 0) r s)

lemma dismiss_flat (i : 2<x) (j : x<y) (bal : Balanced μ x y l)
    (f : Family μ x y l a 0 1 t p g)
    (ok : obstruction J₀ D₀ M₀ H₀ l=0 → bend J₀ D₀ M₀≠0 ∧
      rejectsFlat (rates (ledger μ x y l 0 t (lowPitch μ x y t)))) : False := by
  obtain ⟨_,v,e⟩:=f.low bal
  obtain ⟨u,r,w⟩:=ok (e rfl)
  have h : p=lowPitch μ x y t := (eq_div_iff u).mpr (by linear_combination 4*v)
  have q:=from_motion f p
  rw [sub_self,h] at q
  exact w (straight (flat_frame i j bal) q r)

end LinePath
