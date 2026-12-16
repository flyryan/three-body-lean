module

public import ThreeBody.SpatialShortSparse

/-! # Parameters determined by a signature and the first fourteen orders -/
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

open Counts
namespace Prefix

variable {J : Coeff} {j : Data} {b : ℝ × ℝ × ℝ}
variable {X Y Z : Trial t}

/-- Records of either of the two lengths immediately below the finite threshold. -/
structure MatchAt (J : Coeff) (n : ℕ) (i : Data) : Prop where
  low : 14≤n
  high : n≤15
  possible : Possible i
  agrees : ∀ m≤n, i.coefficient m=J m

/-- A record can have a free velocity component precisely in the perpendicular
case with transverse motion. At order fifteen the partners must also be equal. -/
def Free (n : ℕ) (i : Data) : Prop :=
  i.z=0 ∧ i.p^2 < i.V ∧ (n=14 ∨ i.w=0)

def Allows (J : Coeff) (n : ℕ) : Prop := ∃ i, MatchAt J n i ∧ Free n i

lemma MatchAt.eight (h : MatchAt J n i) : Reads J i := by
  have f (m : ℕ) (hm : m≤14) := (h.agrees m (hm.trans h.low)).symm
  exact ⟨h.possible,f 0 (by decide),f 3 (by decide),f 4 (by decide),f 6 (by decide),
    f 8 (by decide),f 10 (by decide),f 12 (by decide),f 14 (by decide)⟩

/-- At fixed signature, eight coefficients already determine all scalar
parameters except the signs of the cosine and split, and the projection. -/
structure Facts (i j : Data) : Prop where
  size : i.I=j.I
  cusp : i.Λ=j.Λ
  radial : i.p=j.p
  speed : i.V=j.V
  signed : i.a=j.a
  total : i.g=j.g
  single : i.h=j.h
  mix : i.r=j.r
  cosine : i.z^2=j.z^2
  split : i.w^2=j.w^2

structure Rel (i j : Data) : Prop extends Facts i j where
  mixed : i.z*i.y=j.z*j.y

lemma facts (u : Reads J i) (v : Reads J j)
    (hs : signatureOf i=signatureOf j) : Facts i j := by
  have hI := u.size.symm.trans v.size
  have hΛ := u.cusp.symm.trans v.cusp
  have hp := u.radial.symm.trans v.radial
  have ha : i.a=j.a := congrArg Prod.fst hs
  have hg : i.g=j.g := congrArg (fun b => b.2.1) hs
  have hh : i.h=j.h := congrArg (fun b => b.2.2) hs
  have hV : i.V=j.V := by
    have ht := u.offset
    rw [ha,hg,v.offset] at ht
    exact sub_left_inj.mp ht.symm
  have hr : i.r=j.r := by
    have ht := u.possible.balance
    rw [hI,hg,hΛ,hh,←v.possible.balance] at ht
    exact mul_left_cancel₀ (mul_pos v.possible.size
      (v.possible.single.trans v.possible.apart)).ne' ht
  have hw : i.w^2=j.w^2 := by
    have ht := u.possible.gravity
    rw [hg,hh,hr,←v.possible.gravity] at ht
    exact add_right_cancel ((show Odd 3 from ⟨1,rfl⟩).pow_injective
      (mul_left_cancel₀ (by norm_num : (4:ℝ)≠0) ht))
  have hz : i.z^2=j.z^2 := by
    have ht := u.moment
    rw [ha,v.moment,second,second,hh] at ht
    exact mul_left_cancel₀ (by norm_num : (3:ℝ)≠0)
      (sub_left_inj.mp (mul_left_cancel₀ v.possible.single.ne' ht.symm))
  exact ⟨hI,hΛ,hp,hV,ha,hg,hh,hr,hz,hw⟩

lemma rel (hi : MatchAt J n i) (hj : MatchAt J n j)
    (hs : signatureOf i=signatureOf j) : Rel i j := by
  have h := facts hi.eight hj.eight hs
  refine ⟨h,?_⟩
  have ht : i.c13=j.c13 :=
    (hi.agrees 13 ((by decide : 13≤14).trans hi.low)).trans
      (hj.agrees 13 ((by decide : 13≤14).trans hj.low)).symm
  rw [Data.c13,Data.c13,h.cusp,h.single,h.radial,h.cosine] at ht
  apply mul_left_cancel₀ (mul_pos hj.possible.cusp hj.possible.single).ne'
  linear_combination 91/36 * ht

lemma Rel.free (h : Rel i j) (hp : Free n i) : Free n j := by
  obtain ⟨hz,hv,hw⟩ := hp
  refine ⟨?_,by rwa [←h.speed,←h.radial],hw.imp_right fun he => ?_⟩
  · exact (sq_eq_zero_iff.mp (by rw [←h.cosine,hz];norm_num))
  exact (sq_eq_zero_iff.mp (by rw [←h.split,he];norm_num))

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
