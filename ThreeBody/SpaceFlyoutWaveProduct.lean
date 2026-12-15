module

public import ThreeBody.SpaceFlyoutWaveJets

/-! # Graded convolution with an explicit price for discarded products -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
namespace Jet
variable {C : Config} {a d : Jet}
/-- Compute the magnitude once per band before any pairwise products. -/
structure Item where
  band : Band
  cost : ℚ

def tag (C : Config) (f : Band) : Item := ⟨f,f.weight C.speed⟩

def pairCost (C : Config) (f g : Item) : Jet :=
  if f.band.order+g.band.order ≤ C.order then pure ⟨[f.band.times g.band]⟩
  else ⟨0,f.cost*g.cost⟩

def cross (C : Config) (f g : List Item) : Jet :=
  f.foldr (fun r u => g.foldr (fun t v => pairCost C r t+v) 0 + u) 0

lemma pair_ok (hx : Region x p b) (hp : C.speed.Allows p) (f g : Band) :
    (pairCost C (tag C f) (tag C g)).Holds C x b (f.val x*g.val x) := by
  rw [pairCost]
  split
  · apply (pure_val C x b _).revalue
    simp only [tag,Series.val,Series.cons,show Series.total x [] = 0 from rfl,add_zero,
      Band.times_val (speed_pos hx)]
  next hn =>
    change ¬ f.order+g.order ≤ C.order at hn
    simp only [tag,Holds,Series.zero_val,sub_zero,norm_mul,Rat.cast_mul]
    refine (mul_le_mul (f.major hx hp) (g.major hx hp) (norm_nonneg _)
      ((norm_nonneg _).trans (f.major hx hp))).trans ?_
    rw [mul_mul_mul_comm,←pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.b_pos.le hx.b_le (by omega))
      (mul_nonneg (f.cost_nonneg hx hp) (g.cost_nonneg hx hp))

lemma row_ok (hx : Region x p b) (hp : C.speed.Allows p) (f : Band) (g : List Band) :
    ((g.map (tag C)).foldr (fun a d => pairCost C (tag C f) a+d) 0).Holds C x b
      (f.val x * Series.total x g) := by
  induction g with
  | nil =>
    simp only [show Series.total x [] = 0 from rfl,mul_zero,List.map_nil,List.foldr_nil]
    exact zero_val _ _ _
  | cons t ts ih =>
    rw [Series.cons,mul_add,List.map_cons,List.foldr_cons]
    exact (pair_ok hx hp f t).add ih

lemma cross_ok (hx : Region x p b) (hp : C.speed.Allows p) (f g : Series) :
    (cross C (f.data.map (tag C)) (g.data.map (tag C))).Holds C x b (f.val x*g.val x) := by
  rw [Series.val,Series.val,cross]
  induction f.data with
  | nil =>
    simp only [show Series.total x [] = 0 from rfl,zero_mul,List.map_nil,List.foldr_nil]
    exact zero_val _ _ _
  | cons t ts ih =>
    rw [Series.cons,add_mul,List.map_cons,List.foldr_cons]
    exact (row_ok hx hp t _).add ih

def tally (f : List Item) := (f.map Item.cost).sum

lemma tally_eq (C : Config) (f : Series) :
    tally (f.data.map (tag C)) = f.weight C.speed := by
  simp only [tally,List.map_map];rfl

end Jet

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
