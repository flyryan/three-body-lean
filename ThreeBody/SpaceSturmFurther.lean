module

public import ThreeBody.SpaceSturmFirst
public import ThreeBody.SpaceSturmSwing

/-! # The sign conditions at nonstationary candidates -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Classify
open Residue
variable {p : Row} {x k r : ℝ} {z : Data p}

def slope (z : Data p) :=
  -part6 z.center z.spread coord z.kt / part7 z.center z.spread coord z.kt

/-- The last correction uses the previously computed stationary
polynomial and the ratio of the two velocities. -/
def demand (z : Data p) (w m : Residue p) :=
  let a := z.center
  let b := z.spread
  (-w) / (part9 a b coord + part10 a b coord*m + part11 a b coord*m*m)

def rest (z : Data p) (m u : Residue p) : List (Gate p) :=
  let a := z.center
  let b := z.diff
  let j := (1+z.radius/11)*(z.kt-coord)
  let s := z.pace-z.spread*u*(3/2+2*m^2/5)
  let e := (1-a-b)*s+2*j*a*b-z.spread*u*((3/2+m)^2*a+(3/2-m)^2*b)
  let o := (1-a-b)*j+2*s+2*z.spread*u*(9/4-m^2)
  [⟨.positive,u⟩,⟨.nonnegative,s⟩,⟨.nonnegative,s^2-z.load⟩,
    ⟨.nonnegative,e⟩,⟨.nonnegative,e^2-a*b*o^2⟩]

def further (z : Data p) (w : Residue p) : List (Gate p) :=
  let m := slope z
  rest z m (demand z w m)

lemma Fits.slope_ok (h : Fits z k r x) :
    read x (slope z) = Locator.slopeCoeff k r x := by
  simp only [slope,read_div h.root,read_neg,part6_ok h.root,part7_ok h.root,
    h.center,h.spread,read_coord,h.kt,Locator.slopeCoeff]

lemma Fits.demand_ok (h : Fits z k r x) :
    read x (demand z (still z) (slope z)) = Locator.demand k r x := by
  simp only [demand,read_div h.root,read_neg,read_add,read_mul h.root,part9_ok h.root,
    part10_ok h.root,part11_ok h.root,h.center,h.spread,read_coord,h.slope_ok,h.still_ok,
    Locator.demand,Locator.turnCoeff,Narrow.form,mul_one]

lemma Fits.rest_ok (h : Fits z k r x) (m u : Residue p)
    (hm : read x m=Locator.slopeCoeff k r x) :
    (∀ g∈rest z m u, g.holds x) ↔
      0<read x u ∧ Locator.Values k r x (read x u) := by
  simp only [rest,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_true_iff,
    and_true,Gate.holds,Rule.test,read_sub,read_mul h.root,read_add,read_div h.root,
    read_pow h.root,read_one,read_coord,h.radius,h.kt,h.center,h.spread,h.diff,h.pace,h.load,hm]
  repeat rw [read_many]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,sub_nonneg.mp b,c,sub_nonneg.mp d⟩
  exact fun i => ⟨i.speed,sub_nonneg.mpr i.swing,i.gram,sub_nonneg.mpr i.projection⟩

theorem Fits.further_ok (h : Fits z k r x) :
    (∀ g∈further z (still z), g.holds x) ↔
      0<Locator.demand k r x ∧ Locator.Values k r x (Locator.demand k r x) := by
  dsimp only [further]
  rw [h.rest_ok _ _ h.slope_ok,h.demand_ok]

end Classify

end ThreeBody.Space.RootSigns
