module

public import ThreeBody.SpaceFlyoutReduceParcel

/-! # Combining price and cancellation certificates without a numerical oracle -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
variable {C : Config} {v : Rates} {a d : Parcel}

def link (a d : Parcel) : Parcel :=
  ⟨a.poly+d.poly, a.dense+d.dense, a.book++d.book, a.cost+d.cost⟩

lemma link_good (ha : a.Good C v) (hd : d.Good C v) : (link a d).Good C v := by
  refine ⟨?_,?_,?_⟩
  · change (a.poly.data++d.poly.data).all _ = true
    rw [List.all_append,Bool.and_eq_true]
    exact ⟨ha.1,hd.1⟩
  · change condense (a.poly+d.poly) = a.dense+d.dense
    rw [←ha.2.1,←hd.2.1]
    unfold condense
    change Series.mk ((a.poly.data++d.poly.data).map _) = _
    rw [List.map_append];rfl
  intro x p b hx hp hv
  have hh : (link a d).eval = a.eval + d.eval := by
    simp only [Parcel.eval,link,body_append];rfl
  rw [hh]
  apply ((ha.2.2 hx hp hv).add (hd.2.2 hx hp hv)).revalue
  exact (drift_add _ _ _).symm

theorem from_book {q : Ledger}
    (hv : Ready C v) (ha : a.Good C v)
    (hforce : equal v.force ⟨body q,v.force.error⟩ = true)
    (hz : Clean (q ++ a.book) 0)
    (ho : 0 < C.order)
    (hcost : 0 ≤ v.force.error+a.cost) : Checked C a.poly (v.force.error+a.cost) := by
  intro p hp
  refine ⟨ho,by exact_mod_cast hcost,⟨a.poly.weight C.speed,fun h => ?_⟩,?_,?_⟩
  · exact Series.small h hp ha.1
  · intro W s l b h hx
    exact a.poly.derivative h (speed_pos hx)
  intro x b hx
  have ht := hv hx hp
  have hf : (⟨body q,v.force.error⟩ : Jet).Holds C x b (x.torque:ℂ) := by
    rw [←body_sound hforce]
    exact ht.force
  have hh := hf.add (ha.2.2 hx hp ht)
  have he : (body q+body a.book).val x = 0 := by
    rw [←body_append]
    exact total_zero hz x
  change ‖(x.torque:ℂ)+a.poly.drift x-(body q+body a.book).val x‖ ≤ _ at hh
  rw [he,sub_zero] at hh
  rw [Series.rate,show (x.torque:ℂ)+x.χ*a.poly.val x+(a.poly.drift x-x.χ*a.poly.val x) =
    x.torque+a.poly.drift x by ring]
  exact hh

theorem from_books {q : Ledger} {cost₀ : ℚ}
    (hv : Ready C v) (ha : a.Good C v)
    (hforce : equal v.force ⟨body q,v.force.error⟩ = true)
    (hz : Clean (q ++ a.book) 0) (ho : 0 < C.order)
    (hcost : 0 ≤ v.force.error+a.cost)
    (hd : tailCost C (v.force.error+a.cost) ≤ cost₀) :
    Priced C ⟨a.dense,cost₀⟩ :=
  priced (from_book hv ha hforce hz ho hcost) ha.2.1 hd

end Tidal.Shooting.Reduce

end ThreeBody.Space
