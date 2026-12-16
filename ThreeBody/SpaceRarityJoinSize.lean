module

public import ThreeBody.SpaceRarityJoinMode
public import ThreeBody.SpaceRarityJoinSource

/-! # Predicting the sizes of homogeneous polynomials -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero
open Rarity.Arc

open Polynomial
/-- Upper limits on degree and binary coefficient length, respectively. -/
structure Size where
  deg : ℕ
  bits : ℕ

def Sized (f : ℤ[X]) (s : Size) : Prop :=
  f.natDegree≤s.deg ∧ Bound f (2^s.bits)

def width (n : ℕ) := n.log2+1

def benefit (a b : Size) : Size := ⟨max a.deg b.deg,max a.bits b.bits+1⟩

def cost : Mode Size :=
  ⟨fun n => ⟨0,width n⟩, id, benefit, benefit,
    fun a b => ⟨a.deg+b.deg,width (a.deg+b.deg+1)+a.bits+b.bits⟩⟩

lemma to_width (n : ℕ) : n≤2^width n := (Nat.lt_log2_self).le

lemma sized_sum {f g : ℤ[X]} {a b : Size} (hf : Sized f a) (hg : Sized g b) :
    Sized (f+g) (benefit a b) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max hf.1 hg.1),fun i => ?_⟩
  apply (hf.2.plus hg.2 i).trans
  change _ ≤ 2^(max a.bits b.bits+1)
  rw [pow_succ,mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

lemma sized_neg {f : ℤ[X]} {a : Size} (hf : Sized f a) : Sized (-f) a :=
  ⟨by rw [natDegree_neg]; exact hf.1,hf.2.neg⟩

lemma sizes : Tracks (ordinary ℤ[X]) cost Sized := by
  constructor
  · intro i
    change Sized (i : ℤ[X]) ⟨0,width i⟩
    refine ⟨by simp,fun j => ?_⟩
    rw [← Polynomial.C_eq_natCast,coeff_C]
    split
    · simpa using to_width i
    exact Nat.zero_le _
  · exact sized_neg
  · exact sized_sum
  · intro f a g b hf hg
    change Sized (f-g) (benefit a b)
    rw [sub_eq_add_neg]
    exact sized_sum hf (sized_neg hg)
  intro f a g b hf hg
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hf.1 hg.1),fun i => ?_⟩
  apply (hf.2.times hg.2 hf.1 hg.1 i).trans
  change _ ≤ 2^(width (a.deg+b.deg+1)+a.bits+b.bits)
  rw [pow_add,pow_add,Nat.mul_assoc (2^width _)]
  exact Nat.mul_le_mul_right _ (to_width _)

end TestZero

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
