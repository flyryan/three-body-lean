module

public import Bravo.Low
public import Bravo.Read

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
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
/-- Six dates after time 67, including two integer dates. The radius
bounds hold uniformly over the launch box in the physical time units. -/
structure Dates (r:ℝ→ℝ):Prop where
  length : ∀ t≥67,r t∈Ioo (1/324) 12.96
  a : 12.32 < r 98.15
  b : 9.4 < r 100
  c : r 102.11 < 5.1
  d : 11.69 < r 193.34
  e : r 197.30 < 8.7
  f : 9 < r 200

theorem predict (H:MaximalFlight system Q V D f) (ht:(67:ℝ)∈D)
    (hq:‖f 67-at67‖≤1/10000) (hv:‖deriv f 67-v67‖≤1/10000):
    Dates (rangeAt f):=by
  obtain ⟨p,q,s,h⟩:=at_date (snapshot hq hv) ht H
  exact ⟨fun t ht=>(h t ht).2.1,
    high98 s (h _ (by norm_num)).2.2,high100 s (h _ (by norm_num)).2.2,
    low102 s (h _ (by norm_num)).2.2,high193 s (h _ (by norm_num)).2.2,
    low197 s (h _ (by norm_num)).2.2,high200 s (h _ (by norm_num)).2.2⟩

theorem forward (cert:Route firstBox finalBox) (hp:Perturbed Q V)
    (H:MaximalFlight system Q V D f) : Dates (rangeAt f):=by
  obtain ⟨hc,hq,hv⟩:=cert.arrive hp H
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hq hv
  exact predict H (hc 67 (by constructor <;> norm_num)).1 hq hv

theorem twice (cert:Route firstBox finalBox) (hp:Perturbed Q V) :
    ∃! f,MaximalFlight system Q V univ f ∧
      (∀ t,Newton.Apart (f t) (1/1000)) ∧
      Dates (rangeAt f) ∧ Dates (fun t=>rangeAt f (-t)):=by
  obtain ⟨f,w,_⟩:=second_box cert hp
  obtain ⟨g,w',_⟩:=second_box cert hp.neg
  have he:(fun t=>rangeAt f (-t))=rangeAt g:=by
    funext t
    unfold rangeAt
    rw [(flip_future hp.ordinary w.maximal w'.maximal (mem_univ t)).2]
  refine ⟨f,⟨w.maximal,w.clearance,forward cert hp w.maximal,he.symm ▸
    forward cert hp.neg w'.maximal⟩,?_⟩
  intro z hz
  exact funext fun t=>(hz.1.unique w.maximal).2 (mem_univ t)

end Bravo
