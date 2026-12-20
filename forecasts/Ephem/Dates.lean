module

public import Ephem.Bridge
public import Ephem.Middle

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
open Newton.Burrau (terminal)

/-- Two close dates near opposite ends of the radial cycle, and the
independent, round date between them. All clocks are physical. -/
def Windows (r:ℝ→ℝ) :=
  r 999.8682 < 0.284 ∧ r 1000 ∈ Ioo 0.647 0.803 ∧
    r 1000.2983 ∈ Ioo 1.095 1.102

theorem forward (cert:Ledger release fine)
    (hp:Box9 (1/2^1200) Q Seven.initial) (hv:Box9 (1/2^1200) V 0)
    (H:MaximalFlight masses Q V D f):Windows (rangeAt f):=by
  obtain ⟨ht,z⟩:=launch_data cert hp hv H
  obtain ⟨p,q,h,w⟩:=from_sample z ht H
  exact ⟨low_radius h (w 999.8682 (by norm_num)).2,
    round_date h (w 1000 (by norm_num)).2,high_radius h (w 1000.2983 (by norm_num)).2⟩

/-- The general answer for every launch in the public 18-coordinate test
box, given both the original and the tighter last-step ledger. -/
theorem dates (base:Ledger release terminal) (cert:Ledger release fine)
    (hp:Box9 (1/2^1200) Q Seven.initial) (hv:Box9 (1/2^1200) V 0):
    ∃! f,MaximalFlight masses Q V univ f ∧
      (∀ t,Newton.Apart (f t) (1/2500)) ∧
      Windows (rangeAt f) ∧ Windows (fun t=>rangeAt f (-t)):=by
  obtain ⟨f,w,_⟩:=first_box base hp hv
  have hb:Box9 (1/2^1200) (-V) 0:=by
    intro i
    simpa using hv i
  obtain ⟨g,w',_⟩:=first_box base hp hb
  have nr:Nearby ((1/2^1200:ℚ):ℝ) Q V:=
    ⟨Newton.Radix.witness_radius,by push_cast;exact hp,by push_cast;exact hv⟩
  have he:(fun t=>rangeAt f (-t))=rangeAt g:=by
    funext t
    unfold rangeAt
    rw [(flip_future nr.ordinary w.maximal w'.maximal (mem_univ t)).2]
  refine ⟨f,⟨w.maximal,w.clearance,forward cert hp hv w.maximal,he.symm ▸
    forward cert hp hb w'.maximal⟩,?_⟩
  intro z hz
  exact funext fun t=>(hz.1.unique w.maximal).2 (mem_univ t)

end Ephem
