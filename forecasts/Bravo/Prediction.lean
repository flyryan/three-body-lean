module

public import Bravo.Rows

@[expose] public section
noncomputable section
namespace Bravo
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Ephem
open Newton.Pythagoras
open Search (realize point)
open Flyout (left right left_pos right_pos)
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T u v l h r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ σ γ : ℝ}
variable {b₀ δ ε θ θ₀ :ℝ} {i j₀:ℕ}
structure Program (r:ℝ→ℝ) : Prop extends Dates r, Report r

lemma at_section (H:MaximalFlight system Q V D f) (h:67∈D)
    (g:Snapshot (f 67) (deriv f 67)): Report (rangeAt f):=by
  have w:Span f:=⟨g,Ephem.extend H h g.check (by norm_num)⟩
  obtain ⟨_,k⟩:=w.table
  exact k.count

theorem record (cert:Route firstBox finalBox) (hp:Perturbed Q V)
    (H:MaximalFlight system Q V D f) : Program (rangeAt f):=by
  obtain ⟨hc,hq,hv⟩:=cert.arrive hp H
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hq hv
  exact ⟨forward cert hp H, at_section H (hc 67 (by constructor <;> norm_num)).1 (snapshot hq hv)⟩

theorem twice_all (cert:Route firstBox finalBox) (hp:Perturbed Q V) :
    ∃! f,MaximalFlight system Q V univ f ∧
      (∀ t,Newton.Apart (f t) (1/1000)) ∧
      Program (rangeAt f) ∧ Program (fun t=>rangeAt f (-t)):=by
  obtain ⟨f,w,_⟩:=second_box cert hp
  obtain ⟨g,w',_⟩:=second_box cert hp.neg
  have he:(fun t=>rangeAt f (-t))=rangeAt g:=by
    funext t
    unfold rangeAt
    rw [(flip_future hp.ordinary w.maximal w'.maximal (mem_univ t)).2]
  refine ⟨f,⟨w.maximal,w.clearance,record cert hp w.maximal,he.symm ▸
    record cert hp.neg w'.maximal⟩,?_⟩
  intro z hz
  exact funext fun t=>(hz.1.unique w.maximal).2 (mem_univ t)

end Bravo
