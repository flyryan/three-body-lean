module

public import ThreeBody.SpaceFlyoutWavePartial

/-! # Directional derivative of a whole finite correction -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
def Band.diff (f : Band) (i : Axis) : Band := ⟨f.order,f.row.diff f.order i⟩

lemma Band.derivative (h : Dynamics W s l) (hs : 0 < (W s).S) (f : Band) :
    Slope l s (fun v => f.val (W v))
      (pairWith (W s) (fun i => (f.diff i).val (W s)) - (W s).χ * f.val (W s)) := by
  simp only [val,diff,pair_scale]
  apply (f.row.derivative h hs f.order).change_rate
  ring

namespace Series

def diff (P : Series) (i : Axis) : Series := ⟨P.data.map (·.diff i)⟩

noncomputable def drift (P : Series) (x : State) : ℂ :=
  pairWith x (fun i => (P.diff i).val x)

noncomputable def rate (P : Series) (x : State) : ℂ := P.drift x - x.χ*P.val x

lemma derivative (h : Dynamics W s l) (hs : 0 < (W s).S) (P : Series) :
    Slope l s (fun v => P.val (W v)) (P.rate (W s)) := by
  simp only [val,rate,drift,diff]
  induction P.data with
  | nil =>
    simpa only [total,List.map_nil,List.sum_nil,pairWith,combine,
      zero_mul,mul_zero,add_zero,sub_zero] using Slope.constant l s 0
  | cons t ts ih =>
    simp only [cons,List.map_cons,pair_add]
    apply ((t.derivative h hs).add ih).change_rate
    ring

def test (C : Config) (v : Rates) (P : Series) : Jet :=
  v.force + combine (fun i => Jet.mul C (Jet.pure (P.diff i)) (v.component i))

lemma test_ok {C : Config} {v : Rates} (hx : Region x p b) (hp : C.speed.Allows p)
    (hv : v.Valid C x b) (P : Series) :
    (test C v P).Holds C x b ((x.torque:ℂ)+P.drift x) := by
  have ha (i : Axis) := (Jet.pure_val C x b (P.diff i)).mul (hv.component i) hx hp
  exact hv.force.add (((((((ha .turn).add (ha .work)).add (ha .left)).add (ha .right)).add
    (ha .barLeft)).add (ha .barRight)).add (ha .range) |>.add (ha .pace))

end Series

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
