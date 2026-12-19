module

public import Reef.Tape
public import Mathlib.Order.Zorn

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

/-- A maximal differential substitution subject to arbitrary pointwise restrictions. -/
theorem Tape.max {R : Graph} {b : ℂ} (t : Tape b R) (ok : Graph)
    (legal : R ≤ ok) :
    ∃ S : Graph, R ≤ S ∧ Tape b S ∧ S ≤ ok ∧
      ∀ T : Graph, Tape b T → T ≤ ok → S ≤ T → T ≤ S := by
  let F := {U : Graph | Tape b U ∧ U ≤ ok}
  suffices h : ∀ D ⊆ F, IsChain (· ≤ ·) D → ∀ U∈D, ∃ S∈F, ∀ V∈D,V≤S by
    obtain ⟨S,d,⟨i,k⟩,e⟩ := zorn_le_nonempty₀ F h R ⟨t,legal⟩
    exact ⟨S,d,i,k,fun T p q => e ⟨p,q⟩⟩
  intro D h k U m
  let S : Graph := fun x y => ∃ V∈D, V x y
  have i : ∀ V∈D,V ≤ S := fun V l x y p => ⟨V,l,p⟩
  have pair {f g a c} (j : S f a) (l : S g c) :
      ∃ V∈D, V f a ∧ V g c := by
    obtain ⟨V,r,e⟩ := j
    obtain ⟨W,p,q⟩ := l
    rcases k.total r p with x|x
    · exact ⟨W,p,x _ _ e,q⟩
    · exact ⟨V,r,e,x _ _ q⟩
  have w := (h m).1
  refine ⟨S,⟨?_,?_⟩,i⟩
  · refine ⟨fun r => i U m _ _ (w.lit r),i U m _ _ w.ind,?_,?_,?_,?_,?_,?_⟩
    · intro f g a c j l
      obtain ⟨V,v,r,e⟩ := pair j l
      exact i V v _ _ ((h v).1.add r e)
    · rintro f a ⟨V,v,r⟩
      exact i V v _ _ ((h v).1.neg r)
    · intro f g a c j l
      obtain ⟨V,v,r,e⟩ := pair j l
      exact i V v _ _ ((h v).1.mul r e)
    · rintro f a ⟨V,v,r⟩
      obtain ⟨z,q,l⟩ := (h v).1.feed r
      exact ⟨z,i V v _ _ q,l⟩
    · rintro a ⟨V,v,r⟩
      exact (h v).1.sound r
    · rintro I t f ⟨a,V,v,r⟩
      exact (h v).1.simple (t.mono (i _ v)) ⟨a,r⟩
  · rintro x y ⟨V,v,r⟩
    exact (h v).2 _ _ r

end Reef
