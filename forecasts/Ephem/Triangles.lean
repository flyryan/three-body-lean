module

public import Ephem.Profile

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
theorem from_box {B:Bounds M} (hr : 0 < r) (he : M.energyOf Q V ≤ e)
    (hw : Witness M r Q V f) (hd : Detection.Hyperbolic M univ f)
    (hf : Reading B (f T) (deriv f T) a b) (hs : Bands M e a b c l h) :
    Profile M f T a b c :=by
  obtain ⟨X,Y,W,S,g⟩:=comparison hw.maximal hd
  apply certify hw.maximal g (mem_univ _) hf _ hs
  filter_upwards with t
  have ho:=(hw.clearance t).ordinary hr
  exact ((hw.maximal.flight.laws t (mem_univ t)).regular ho).1.le.trans he

open Seven (masses initial)
open Newton.Family (Box9)
open Newton.Radix (Ledger release)
open Newton.Burrau (terminal)

theorem first (cert:Ledger release terminal)
    (hp:Box9 (1/2^1200) Q initial) (hv:Box9 (1/2^1200) V 0) :
    ∃! f,Witness masses (1/2500) Q V f ∧ Profile masses f 72 9 (35/100) 3:=by
  obtain ⟨f,hf,hu⟩:=first_box cert hp hv
  have nr:Nearby ((1/2^1200:ℚ):ℝ) Q V:=
    ⟨Newton.Radix.witness_radius,by push_cast;exact hp,by push_cast;exact hv⟩
  obtain ⟨ht,hd⟩:=Detection.burrau_detection cert hp hv hf.maximal
  exact ⟨f,⟨hf,from_box (by norm_num) nr.energy hf (hd.hyperbolic ht hf.maximal)
    (first_terminal cert nr hf.maximal) first_bands⟩,fun _ h=>hu _ h.1⟩

open Newton.Pythagoras

theorem second (cert:Route firstBox finalBox) (hp:Perturbed Q V) :
    ∃! f,Witness system (1/1000) Q V f ∧ Profile system f 67 14 (11/4) (47/10):=by
  obtain ⟨f,hf,hu⟩:=second_box cert hp
  obtain ⟨_,hq,hv⟩:=cert.arrive hp hf.maximal
  obtain ⟨ht,hd⟩:=(cert.detection hp hf.maximal).2.2 162 le_rfl
  exact ⟨f,⟨hf,from_box (by norm_num) hp.energy hf (hd.hyperbolic ht hf.maximal)
    (second_reading hq hv) second_bands⟩,fun _ h=>hu _ h.1⟩

end Ephem
