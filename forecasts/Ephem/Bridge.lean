module

public import Ephem.Outside
public import Ephem.Instrument
public import Ephem.Pivot

@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

open Seven (masses)
open Search (realize point)

open Newton.Family (Box9)
open Newton.Radix (Ledger release)

/-- The physical separation itself, in the original units. -/
def rangeAt (f:ℝ→Triple3) (t:ℝ) := ‖pair (f t)‖

lemma launch_data (cert:Ledger release fine)
    (hp:Box9 (1/2^1200) Q Seven.initial) (hv:Box9 (1/2^1200) V 0)
    (H:MaximalFlight masses Q V D f):
    72∈D ∧ Sample (f 72) (deriv f 72):=by
  have nr:Nearby ((1/2^1200:ℚ):ℝ) Q V:=
    ⟨Newton.Radix.witness_radius,by push_cast;exact hp,by push_cast;exact hv⟩
  have ha: Newton.At release D f:=by
    have he: release = starting (1/(2:ℚ)^1200) := by
      change ({Newton.Burrau.launch with eq := 2*1/(2:ℚ)^1200, ev := 2*1/(2:ℚ)^1200} :
        Newton.Box) = _
      rw [mul_div_assoc]
      rfl
    rw [he]
    exact nr.at_launch H
  have hc:=(cert.flight H ha).1
  have ht:=hc.mem
  have hb:=hc.close
  have ht' : (fine.time:ℝ)=72:=by norm_num [fine]
  rw [ht'] at ht
  rw [Newton.Holds,ht',show (fine.eq:ℝ)=1/10^14 by norm_num [fine],
    show (fine.ev:ℝ)=1/10^14 by norm_num [fine]] at hb
  exact ⟨ht,sample_box hb.1 hb.2⟩

/-- Constants calibrated on the entire spatial launch box. -/
def DataAt (p q t r:ℝ) :=
  Readout 9 p q (7.305105*(t-72)) 0.165 0.0017 16.289425 16.289941 r

lemma from_sample (h:Sample (f 72) (deriv f 72)) (hT:(72:ℝ)∈D)
    (H:MaximalFlight masses Q V D f) :
    ∃ p q:ℝ,Inputs p q ∧ ∀ t∈Icc (72:ℝ) 1001,t∈D ∧ DataAt p q t (rangeAt f t):=by
  refine ⟨firstLift masses f 72,secondLift masses f 72,⟨h.inputs.1,h.inputs.2⟩,?_⟩
  intro t ht
  have z:=h.settings.observe H hT ht.1 (σ:=0.165) (by linarith only [ht.2,h.paid.1]) h.paid.2
  rw [gm_first] at z
  exact z

end Ephem
