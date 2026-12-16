module

public import ThreeBody.SpatialMassBandInterior
public import ThreeBody.SpaceRarityOptimal

/-! # Exactly two solutions of the first transition equation near the minimum -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

lemma located (hr : floorLevel≤r) (h : active r k) : 250<k ∧ k<450 := by
  obtain ⟨t,hg⟩ := place hr h
  have e := hg.region
  exact ⟨lt_of_mul_lt_mul_right (by linarith only [e.left,e.high] : 250*t<k*t) e.pos.le,
    lt_of_mul_lt_mul_right (by linarith only [e.low,e.right] : k*t<450*t) e.pos.le⟩

lemma smooth (hx : 1<x) : ContinuousOn summit (Icc x y) :=
  fun _ h => (summit_cont (hx.trans_le h.1)).continuousWithinAt

structure Roots (r x y : ℝ) : Prop where
  left : 250<x
  right : y<450
  gap : x<y
  first : summit x=r
  second : summit y=r

lemma roots (hr : floorLevel≤r) (h : Best k) (hh : r<summit k) :
    ∃ x y, Roots r x y ∧ x<k ∧ k<y := by
  obtain ⟨hx,hy⟩ := located hr ⟨h.curve,hh.le⟩
  have h₁ : summit 250<r := by
    by_contra! he
    exact (lt_irrefl _) (located hr (k:=250) ⟨by norm_num,he⟩).1
  have h₂ : summit 450<r := by
    by_contra! he
    exact (lt_irrefl _) (located hr (k:=450) ⟨by norm_num,he⟩).2
  obtain ⟨x,hx',he⟩ := intermediate_value_Icc hx.le (smooth (by norm_num))
    (show r∈Icc _ _ from ⟨h₁.le,hh.le⟩)
  obtain ⟨y,hy',hf⟩ := intermediate_value_Icc' hy.le (smooth h.curve)
    (show r∈Icc _ _ from ⟨h₂.le,hh.le⟩)
  have ha : x<k := hx'.2.lt_of_ne (fun e => hh.ne (he.symm.trans (congrArg summit e)))
  have hb : k<y := hy'.1.lt_of_ne (fun e => hh.ne (hf.symm.trans (congrArg summit e.symm)))
  exact ⟨x,y,⟨hx'.1.lt_of_ne (fun e => h₁.ne ((congrArg summit e).trans he)),
    hy'.2.lt_of_ne (fun e => h₂.ne ((congrArg summit e.symm).trans hf)),ha.trans hb,he,hf⟩,ha,hb⟩

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
