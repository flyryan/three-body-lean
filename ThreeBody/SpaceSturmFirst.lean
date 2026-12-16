module

public import ThreeBody.SpaceSturmData
public import ThreeBody.SpaceSturmQuiet

/-! # Filtering the roots for the early and stationary tests -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Classify
open Residue
variable {p : Row} {x k r : ℝ} {z : Data p}

def first (z : Data p) : List (Gate p) :=
  [⟨.positive,coord⟩,⟨.positive,1/16-coord⟩,
   ⟨.positive,z.center⟩,⟨.positive,z.spread⟩,
   ⟨.positive,1/36-(z.center+z.diff)⟩,
   ⟨.nonnegative,z.pace⟩,⟨.nonnegative,z.pace^2-z.load⟩]

/-- On candidate roots in the open interval the determinant is positive,
so the scale equation is automatic. -/
theorem Fits.first_iff (h : Fits z k r x) (hk : 0<k) (hr : 0<r)
    (hx : x∈Locator.candidates k r) :
    (∀ g∈first z, g.holds x) ↔ Locator.Room k r x := by
  simp only [first,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_true_iff,and_true,Gate.holds,Rule.test,read_sub,read_add,read_div h.root,
    read_one,read_coord,h.center,h.spread,h.diff,h.pace,h.load,read_pow h.root]
  rw [read_many,read_many,sub_pos,sub_pos,sub_nonneg]
  constructor
  · rintro ⟨ht,he,hc,hs,hn,hm,hv⟩
    have hd := (Locator.det_pos ht he hk).ne'
    have hb := (Locator.root_iff hr).mp hx
    rw [←Locator.scale_formula _ _ _ hd] at hb
    exact ⟨ht,he,hc,hs,hn,(mul_eq_zero.mp hb).resolve_right (pow_ne_zero _ hd),hm,hv⟩
  exact fun a => ⟨a.time,a.early,a.center,a.spread,a.narrow,a.motion,a.capacity⟩

def still (z : Data p) := part8 z.center z.spread coord z.kt

def alignment (z : Data p) :=
  let a := z.center
  let b := z.spread
  part4 a b coord*part7 a b coord z.kt - part5 a b coord*part6 a b coord z.kt

theorem Fits.still_ok (h : Fits z k r x) :
    read x (still z) = Locator.residual k r x := by
  rw [still,part8_ok h.root,h.center,h.spread,read_coord,h.kt,Locator.residual]

theorem Fits.alignment_ok (h : Fits z k r x) :
    read x (alignment z) = Locator.minor k r x := by
  simp only [alignment,read_sub,read_mul h.root,part4_ok h.root,part5_ok h.root,
    part6_ok h.root,part7_ok h.root,h.center,h.spread,read_coord,h.kt,Locator.minor]

end Classify

end ThreeBody.Space.RootSigns
