module

public import ThreeBody.SpatialOddTestCompanion

/-! # Physical observations at a prescribed first collision date -/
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


namespace OddTest
open Mirror
variable {j : Data} {X : Trial t}


variable {l : ℝ}

def spinVector (X : Trial t) := total X.mass X.start X.speed

def At (G : ℝ) (X : Trial t) := Similarity.Eligible G X ∧ lengthAt X.path t=0

lemma move (j : Launch i M R ℓ t Q V D f) (hv : i.p^2 < i.V)
    (hl : 0<l) (hs : 0<s) (ht : l^3*s=t) :
    ∃ X : Trial s, X.mass=M ∧ At M.G X ∧ X.energy=l^2*energy i ∧
      spinVector X=l⁻¹ • angular i ∧ Parameters.signal X=Similarity.change l (record i) := by
  have hd := j.global hv
  subst D
  have H := Similarity.global hl j.run.maximal
  let X : Trial s := ⟨M,_,_,univ,_,H,mem_univ _⟩
  have he : spinVector X=l⁻¹ • angular i := by
    change total M ((l^2)⁻¹ • Q) (l • V)=_
    rw [Similarity.vector hl,j.vector]
  have hc := Dates.scaled_hit ht j.run.sight.zero
  refine ⟨X,rfl,⟨⟨rfl,rfl,hs,Alternatives.collision hc,?_,?_⟩,hc⟩,?_,he,?_⟩
  · change 0<‖spinVector X‖^2
    rw [he]
    exact pow_pos (norm_pos_iff.mpr
      (smul_ne_zero (inv_ne_zero hl.ne') (j.allowed.angular_ne hv))) _
  · intro u hu
    change Sundman.ordinary (Similarity.motion l f u)
    rw [Similarity.motion,Scale.regular_iff (by positivity)]
    exact (j.run.before _ ⟨mul_nonneg (pow_pos hl _).le hu.1,
      (mul_lt_mul_of_pos_left hu.2 (pow_pos hl 3)).trans_eq ht⟩).2
  · change M.energyOf ((l^2)⁻¹ • Q) (l • V)=_
    rw [Similarity.energy hl,j.run.total]
  funext n
  exact (Similarity.row (analytic_chart j.run.maximal (regular_launch j.run.maximal)
    j.run.sight.here) ht n).trans (congrArg _ (j.whole.reads n))

def Reflects (X : Trial t) := Mirror.Reversible X.mass X.life X.path t

lemma broken (hx : X.hit) : ¬Reflects X ↔ Broken (Parameters.signal X) :=
  not_congr (Mirror.iff_test X.valid X.inside hx)

lemma broken_scale (h : Broken (record i)) (hl : 0<l) :
    Broken (Similarity.change l (record i)) := by
  rintro ⟨h₃,h₁₃,h₁₅⟩
  exact h ⟨(mul_eq_zero.mp h₃).resolve_left (Similarity.positive hl 3).ne',
    (mul_eq_zero.mp h₁₃).resolve_left (Similarity.positive hl 13).ne',
    (mul_eq_zero.mp h₁₅).resolve_left (Similarity.positive hl 15).ne'⟩

end OddTest
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
