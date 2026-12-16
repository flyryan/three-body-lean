module

public import ThreeBody.SpatialAliasFailure

/-! # Normalizing the mass scale without varying gravity -/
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
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)
open Axial
open Ejection.Line (pt)
namespace Ambiguous
variable {q v l m z i u' : ℝ}

/-- Choose a positive mass triple with G = 1, marker = 1, ratio q,
and normalized symmetric split s = 4bc/(b+c)^2. -/
theorem masses_with (hq : 0 < q) (hs : 0 < s) (hu : s < 1) :
    ∃ M : Masses, M.G=1 ∧ marker M=1 ∧ ratioOf M=q ∧
      4*share M=s ∧ M.m₂>M.m₃ := by
  let a := ((1+q)/q^3)^((↑(5:ℕ):ℝ)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have h₅ : a^5=(1+q)/q^3 :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide)
  let m := √(1-s)
  have hm : 0 < m := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have hh : m^2=1-s := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have hv : 0 < 1-m := by nlinarith only [hs,hh]
  let b := a*q*(1+m)/2
  let c := a*q*(1-m)/2
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := by unfold c; positivity
  let M : Masses := ⟨a,b,c,1,ha,hb,hc,one_pos⟩
  have ht : b+c=a*q := by unfold b c; ring
  have hr : ratioOf M=q := by
    change (b+c)/a=q
    rw [ht,mul_div_cancel_left₀ _ ha.ne']
  refine ⟨M,rfl,?_,hr,?_,?_⟩
  · rw [marker_ratio,hr]
    change 1^2*a^5*(q^3/(1+q))=1
    rw [h₅]
    field_simp
  · change 4*(b/(b+c)*(c/(b+c)))=s
    rw [ht]
    unfold b c
    field_simp
    linarith only [hh]
  change c < b
  unfold c b
  linarith only [mul_pos (mul_pos ha hq) hm]

lemma same_residue (hm : marker M=1) (hn : marker N=1)
    (he : share M^3*cap (ratioOf M)=share N^3*cap (ratioOf N)) :
    signature M=signature N := by
  rw [invariant,invariant,hm,hn] at he
  linarith only [he]

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
