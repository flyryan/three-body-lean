module

public import Drive.Count

@[expose] public section
noncomputable section
namespace Drive
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Seven (masses)
open Ephem
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3} {D : Set ℝ}
  {a b c d e k s t T u v l h r p q x y σ ε θ θ₀ : ℝ} {i j : ℕ}

open Newton.Family (Box9)
open Newton.Radix (Ledger release)
open Newton.Burrau (terminal)

theorem Span.of_launch (H:MaximalFlight masses Q V D f)
    (h:72∈D) (g:Sample (f 72) (deriv f 72)):
    Span f:= ⟨g,extend H h g.check (by norm_num)⟩

theorem record (H:MaximalFlight masses Q V D f)
    (h:72∈D) (g:Sample (f 72) (deriv f 72)):Report (rangeAt f):=by
  obtain ⟨_,k⟩:=(Span.of_launch H h g).table
  exact k.count

/-- The theorem at the initial launch is uniform on the certified spatial box. -/
theorem counts (base:Ledger release terminal) (cert:Ledger release fine)
    (hp:Box9 (1/2^1200) Q Seven.initial) (hv:Box9 (1/2^1200) V 0):
    ∃! f,MaximalFlight masses Q V univ f ∧
      (∀ t,Newton.Apart (f t) (1/2500)) ∧
      Report (rangeAt f) ∧ Report (fun t=>rangeAt f (-t)):=by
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
  have z:=launch_data cert hp hv w.maximal
  have z':=launch_data cert hp hb w'.maximal
  refine ⟨f,⟨w.maximal,w.clearance,record w.maximal z.1 z.2,he.symm ▸
    record w'.maximal z'.1 z'.2⟩,?_⟩
  intro x hx
  exact funext fun t=>(hx.1.unique w.maximal).2 (mem_univ t)

end Drive
