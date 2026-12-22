module

public import LineHinge.Roots

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open Tangent

/-- The short equation after cancellation of the pure moments. -/
def tangent (t : F) (n : ℕ) : F :=
  let φ:=chart Tangent.number (vary t)
  (polar (φ (Tangent.number 1) 0) (φ 0 (Tangent.number 1)) n).slope

def blocked (t h : F) : Prop :=
  let s:=chart Int.cast t h 1
  let b:=chart Int.cast t 1 (0:F)
  s.pivot Int.cast≠0 ∧ b.P≠0 ∧ tangent t 2≠0 ∧
    rejects (near s b (tangent t))

set_option maxHeartbeats 4500000
set_option maxRecDepth 6600

lemma jam₀ : blocked 0 (-8) := by unfold blocked rejects; decide +kernel
lemma jam₁ : blocked 1 3 := by unfold blocked rejects; decide +kernel
lemma jam₂ : blocked 2 4 := by unfold blocked rejects; decide +kernel
lemma jam₃ : blocked 35 14 := by unfold blocked rejects; decide +kernel

/-- Linear coefficients of the two functions at direction 1 and zero rate.
The first variable is the direction and the second is the rate. -/
def atPole (t l : Tangent) :=
  let x:=chart Tangent.number t (Tangent.number 1) l
  let y:=x.ordinary (Tangent.number 1) (Tangent.number 34)
  ((x.sixth Tangent.number).slope,(small (run Tangent.number y false)).slope)

lemma first_slope : atPole (vary 1) 0=(55,21) := by decide +kernel
lemma second_slope : atPole (hold 1) (vary 0)=(38,43) := by decide +kernel
lemma nonsingular : (55: F)*43-21*38≠0 := by decide +kernel

end

end LineHinge
