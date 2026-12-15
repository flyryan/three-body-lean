module

public import ThreeBody.SpaceFlyoutRecognition
public import ThreeBody.SpatialCauchy

/-! # Reading strict inequalities on real data -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Detect

def positive (q : Number) (n : ℕ) : Bool := decide (0 < lower (q.data n))

lemma positive_sound {q : Number} {n : ℕ} (h : positive q n = true) : 0 < q.val :=
  q.rep.positive_iff.mp ⟨n,of_decide_eq_true h⟩

lemma positive_eventual {q : Number} (h : 0 < q.val) :
    ∀ᶠ n : ℕ in atTop, positive q n = true :=
  (q.rep.positive h).mono fun _ hn => decide_eq_true hn

/-- The six observed differences in the same order as Detection.Six.
All entries are computable from ring operations. -/
structure Scores where
  binding : Number
  outward : Number
  distance : Number
  radial : Number
  work : Number
  torque : Number

def Scores.pass (x : Scores) (n : ℕ) : Bool :=
  positive x.binding n && positive x.outward n && positive x.distance n &&
  positive x.radial n && positive x.work n && positive x.torque n

def Scores.Positive (x : Scores) : Prop :=
  0 < x.binding.val ∧ 0 < x.outward.val ∧ 0 < x.distance.val ∧
  0 < x.radial.val ∧ 0 < x.work.val ∧ 0 < x.torque.val

lemma Scores.sound {x : Scores} {n : ℕ} (h : x.pass n = true) : x.Positive := by
  simp only [pass,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩
  exact ⟨positive_sound a,positive_sound b,positive_sound c,positive_sound d,
    positive_sound e,positive_sound f⟩

lemma Scores.eventual {x : Scores} (h : x.Positive) : ∀ᶠ n : ℕ in atTop, x.pass n = true := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  filter_upwards [positive_eventual a,positive_eventual b,positive_eventual c,
    positive_eventual d,positive_eventual e,positive_eventual f] with n ha hb hc hd he hf
  simp only [pass,ha,hb,hc,hd,he,hf,Bool.and_self]

end Detect
end Enclosures

end ThreeBody.Space
