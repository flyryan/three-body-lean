module

public import ThreeBody.SpatialSparseSquare

/-! # Two sign choices after the finite list of signatures suffice at every angle -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Sparse

open Counts Turning
variable {J : Coeff} {j : Data} {X Y Z : Trial t}
open Lift.Prefix Continuum

def anchor (i : Data) := if i.z=0 then i.w else i.z

def branch (i : Data) := decide (0 ≤ anchor i * centered i)

abbrev Tag := KeyType × Bool

def tag (i : Data) : Tag := (key i,branch i)

lemma sign_test {u v : ℝ} (hs : decide (0 ≤ u)=decide (0 ≤ v))
    (hq : u^2=v^2) : u=v := by
  have hh : (0≤u)=(0≤v) := by
    simpa only [decide_eq_true_eq] using congrArg (fun b : Bool => b=true) hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with he|he
  · exact he
  by_cases h : 0≤u
  · linarith only [h,hh.mp h,he]
  linarith only [h,mt hh.mpr h,he]

lemma centered_product (hi : Input J i) (hj : Input J j) (hs : tag i=tag j) :
    anchor i * centered i=anchor j * centered j := by
  have hk : key i=key j := congrArg Prod.fst hs
  have hr := facts hi.eight hj.eight (congrArg Prod.fst hk)
  apply sign_test (congrArg Prod.snd hs)
  rw [mul_pow,mul_pow,squared hi hj hk]
  by_cases hz : i.z=0
  · have hz' : j.z=0 := sq_eq_zero_iff.mp (by rw [←hr.cosine,hz];norm_num)
    simp only [anchor,hz,hz',ite_true,hr.split]
  have hz' : j.z≠0 := fun h => hz (sq_eq_zero_iff.mp (by rw [hr.cosine,h];norm_num))
  simp only [anchor,ite_eq_right hz,ite_eq_right hz',hr.cosine]

lemma match_geometry (hi : Input J i) (hj : Input J j) (hs : tag i=tag j) :
    Rel i j ∧ Prefix.Aligned i j := by
  have hk : key i=key j := congrArg Prod.fst hs
  have hr := facts hi.eight hj.eight (congrArg Prod.fst hk)
  have he := centered_product hi hj hs
  by_cases hz : i.z=0
  · have hz' : j.z=0 := sq_eq_zero_iff.mp (by rw [←hr.cosine,hz];norm_num)
    refine ⟨⟨hr,by rw [hz,hz',zero_mul,zero_mul]⟩,?_⟩
    simp only [anchor,hz,hz',ite_true,centered,mul_zero,sub_zero] at he
    by_cases hw : i.w=0
    · have hw' : j.w=0 := sq_eq_zero_iff.mp (by rw [←hr.split,hw];norm_num)
      have hy := squared hi hj hk
      simp only [centered,hz,hz',mul_zero,sub_zero] at hy
      simpa only [Prefix.Aligned,hz,hz',hw,hw',neg_zero,true_and] using
        sq_eq_sq_iff_eq_or_eq_neg.mp hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr.split with h|h
    · rw [←h] at he
      exact Or.inl ⟨hz.trans hz'.symm,h,mul_left_cancel₀ hw he⟩
    rw [show j.w= -i.w by linarith only [h],neg_mul,←mul_neg] at he
    exact Or.inr ⟨by rw [hz,hz',neg_zero],h,mul_left_cancel₀ hw he⟩
  have hz' : j.z≠0 := fun h => hz (sq_eq_zero_iff.mp (by rw [hr.cosine,h];norm_num))
  have hr' : Rel i j := by
    refine ⟨hr,?_⟩
    simp only [anchor,ite_eq_right hz,ite_eq_right hz',centered,hr.radial] at he
    linear_combination he+5*j.p*hr.cosine
  exact ⟨hr',Prefix.along hr' hz (congrArg Prod.snd hk)⟩

lemma tags : Limits (fun k => ∃ i, Input J i ∧ tag i=k) 480 := by
  obtain ⟨s,hs,h⟩ := Counts.list (J:=J)
  refine ⟨(s ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset Bool),?_,?_⟩
  · rw [Finset.card_product,Finset.card_product,Finset.card_univ,Fintype.card_bool]
    omega
  rintro k ⟨i,hi,rfl⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h _ ⟨i,hi.eight,rfl⟩,
    Finset.mem_univ _⟩,Finset.mem_univ _⟩

end Sparse
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
