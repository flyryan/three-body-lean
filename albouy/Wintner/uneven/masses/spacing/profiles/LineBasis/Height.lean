module

public import LineBasis.Scaling
public import LineBasis.Match

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam

namespace Axes
variable {A : Axes}

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {a p w s c : ℝ} {J : Label→Label→ps} {P : Slot→Label→ps}

open EqualStep
variable {β δ t : ℝ} {L M N : Label→ps}

/-- The only change of metric is multiplying the middle Cartesian
component by the signed shear. This works for either choice of sign. -/
lemma from_ledger
    (r : LineGuard.Ledger A.mass A.u A.v A.rate a β δ t p w J L M N)
    (h : 4*β^2=1) (v : A.T=β • shape δ t) :
    A.Record a (β*p) w 1 4 J (triple L (res β M) N) where
  table q := by
    cases q
    · rw [initial,speed,one_smul,v]
      exact r.first
    · simp only [initial,speed,v]
      have e:=table_res r.second β
      rw [show (fun _ : Label=>(0:ℝ))=(0:Label→ℝ) by rfl,smul_zero] at e
      have z : β • (fun i=>p*A.X i+shape δ t i)=(β*p) • A.X+β • shape δ t := by
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
        ring
      rw [←z]
      exact e
    exact r.third
  base := r.start
  inverse i j k := by rw [dist_res _ _ _ h];exact r.law i j k
  planar := by
    rw [triple,triple,triple,bracket_res]
    change _*Horizon.tri _ _ _=0
    rw [r.flat,mul_zero]

end Axes

end LineBasis
