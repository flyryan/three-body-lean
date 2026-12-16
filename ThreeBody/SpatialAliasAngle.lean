module

public import ThreeBody.SpatialAliasFrame

/-! # A tilted ray with exactly the same signed term -/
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

lemma angle (hn : -1 < a) (ha : a < 2) (N : Masses) :
    ∃ d : E, ‖d‖=1 ∧ aspect (point N) d=a := by
  let z := √((a+1)/3)
  have hz : z^2=(a+1)/3 := Real.sq_sqrt (by linarith)
  have hp : 0 ≤ 1-z^2 := by linarith
  let w : E := !₂[z,√(1-z^2),0]
  have hw : ‖w‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [norm3,w,Real.sq_sqrt hp]
  have hc : cosine (point N) w=z := by
    rw [cosine,distance,point]
    have hh := radius_pos N
    simp [dot3,pt,w]
    field_simp
  refine ⟨w,hw,?_⟩
  rw [cosine_sq,hc,hz]
  ring

lemma flip_angle (x w : E) : aspect x (-w)=aspect x w := by
  rw [aspect,inner_neg_right,neg_sq,aspect]

lemma flip_sign (M : Masses) (x w : E) :
    Axial.signed M x (-w)= -Axial.signed M x w := by
  rw [Axial.signed,Axial.signed,flip_angle,cosine,cosine,inner_neg_right]
  ring

namespace Pair
variable (data : Pair M N l)
include data

lemma squared (h : contrast M 2=contrast N (aspect (point N) w)) :
    Axial.signed M (point M) (pt 1) ^ 2 = Axial.signed N (point N) w ^ 2 := by
  have hl : 0 < l := by linarith only [data.incline]
  have hq := ratio_pos M
  apply mul_right_cancel₀ (by positivity : (1+ratioOf M)^2*(27*(1+l))≠0)
  rw [←mul_assoc _ ((1+ratioOf M)^2) (27*(1+l)),
    ←mul_assoc _ ((1+ratioOf M)^2) (27*(1+l)),←mul_pow,←mul_pow,true_size (axial M),gain_formula data.change h]
  linear_combination 36*data.balance

lemma direction :
    ∃ w : E, ‖w‖=1 ∧ 0 < aspect (point N) w ∧ aspect (point N) w < 2 ∧
      contrast M 2=contrast N (aspect (point N) w) ∧
      Axial.signed M (point M) (pt 1)=Axial.signed N (point N) w := by
  have hl : 0 < l := by linarith only [data.incline]
  have hs : 0 < 2/(1+l) := by positivity
  have hu : 2/(1+l)<2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨w,hw,ha⟩ := angle (by linarith : -1 < 2/(1+l)) hu N
  have h : contrast M 2=contrast N (aspect (point N) w) := by
    rw [contrast,contrast,data.change,ha,div_div]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (data.squared h) with he|he
  · exact ⟨w,hw,ha.symm ▸ hs,ha.symm ▸ hu,h,he⟩
  exact ⟨-w,by rw [norm_neg,hw],by rw [flip_angle,ha];exact hs,
    by rw [flip_angle,ha];exact hu,by rw [flip_angle];exact h,by rw [flip_sign];exact he⟩

end Pair

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
