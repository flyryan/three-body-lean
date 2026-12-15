module

public import ThreeBody.SpaceFlyoutReduceColorProof

/-! # Linear pieces of the harmonic certificate -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
variable {x : State} {p b : ℝ} {z : ℂ} {C : Config} {v : Rates}

/-- Retain the individual products until all eight derivatives are in hand. -/
def rawProduct (C : Config) (U : Series) (d : Jet) :=
  let f := U.data.map (Jet.tag C)
  let g := d.series.data.map (Jet.tag C)
  (Jet.cross C f g).widen (Jet.tally f * d.error)

lemma raw_product_ok (hx : Region x p b) (hp : C.speed.Allows p)
    {d : Jet} (hd : d.Holds C x b z) (U : Series) :
    (rawProduct C U d).Holds C x b (U.val x * z) := by
  apply (Jet.cross_ok hx hp U d.series).widen
  rw [Jet.tally_eq,Rat.cast_mul,←mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul (U.quick hx hp) hd (norm_nonneg _) ((norm_nonneg _).trans (U.quick hx hp))

def subtotal (C : Config) (v : Rates) (P : Series) : Jet :=
  cut (combine (fun i => rawProduct C (P.diff i) (v.component i)) +
    Jet.pure P.correction)

lemma subtotal_ok (hx : Region x p b) (hp : C.speed.Allows p)
    (hv : v.Valid C x b) (P : Series) :
    (subtotal C v P).Holds C x b (P.drift x) := by
  have ha (i : Axis) := raw_product_ok hx hp (hv.component i) (P.diff i)
  rw [subtotal,cut_eq]
  apply Jet.Holds.cut
  have hb := (((((((ha .turn).add (ha .work)).add (ha .left)).add (ha .right)).add
    (ha .barLeft)).add (ha .barRight)).add (ha .range) |>.add (ha .pace))
  apply (hb.add (Jet.pure_val C x b P.correction)).revalue
  rw [P.correction_zero hx,add_zero];rfl

lemma drift_add (P Q : Series) (x : State) : (P+Q).drift x = P.drift x + Q.drift x := by
  have he (i : Axis) : (P+Q).diff i = P.diff i + Q.diff i := by
    change Series.mk ((P.data++Q.data).map _) = _
    rw [List.map_append];rfl
  simp only [Series.drift,he,Series.add_val,pair_add]

/-- A packet contains any proposed polynomial and a proposed ledger,
together with the error paid for its high-degree terms. -/
structure Parcel where
  poly : Series
  dense : Series
  book : Ledger
  cost : ℚ

def Parcel.eval (a : Parcel) : Jet := ⟨body a.book,a.cost⟩

def Parcel.Good (C : Config) (v : Rates) (a : Parcel) : Prop :=
  a.poly.above 1 = true ∧ condense a.poly = a.dense ∧
    ∀ {x : State} {p b : ℝ}, Region x p b → C.speed.Allows p → v.Valid C x b →
      a.eval.Holds C x b (a.poly.drift x)

theorem Parcel.check (a : Parcel) (C : Config) (v : Rates)
    (hh : a.poly.above 1 = true)
    (hi : equal (Jet.pure (condense a.poly)) (Jet.pure a.dense) = true)
    (hs : equal (subtotal C v a.poly) a.eval = true) : a.Good C v := by
  refine ⟨hh,congrArg Jet.series (exact_tile hi),?_⟩
  intro x p b hx hp hv
  rw [←exact_tile hs]
  exact subtotal_ok hx hp hv _

end Tidal.Shooting.Reduce

end ThreeBody.Space
