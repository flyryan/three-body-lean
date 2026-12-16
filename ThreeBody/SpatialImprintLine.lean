module

public import ThreeBody.SpatialImprintRadial

/-! # A collision on the line of sight also fixes the Gram matrix -/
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

lemma axial_projection (hx : 0 < ‖x‖) (hd : ‖d‖=1) (ha : aspect x d=2) :
    ‖x‖^2 * ‖d‖^2 = ⟪x,d⟫^2 := by
  unfold aspect at ha
  have hh := (div_eq_iff (pow_ne_zero 2 hx.ne')).mp (sub_eq_iff_eq_add.mp ha)
  rw [hd,one_pow,mul_one]
  linarith only [hh]

lemma OuterGram.axial (ho : OuterGram x y A B) (hx : 0 < ‖x‖)
    (hd : ‖d‖=1) (hw : ‖w‖=1)
    (ha : aspect x d=2) (he : ⟪x,d⟫=⟪A,w⟫) : Gram x y d A B w := by
  refine ⟨ho.nx,ho.ny,hd.trans hw.symm,ho.xy,he,?_⟩
  have hr := axial_projection hx hd ha
  have hr' := hr
  rw [ho.nx,hd,←hw,he] at hr'
  apply mul_left_cancel₀ (pow_ne_zero 2 hx.ne')
  rw [real_inner_comm d y,real_inner_comm w B,radial_projection hr,ho.nx,ho.xy,he,
    radial_projection hr']

lemma OuterGram.line (ho : OuterGram x y A B) (hx : 0 < ‖x‖)
    (hd : ‖d‖=1) (hw : ‖w‖=1)
    (ha : aspect x d=2) (hb : aspect A w=2) :
    Gram x y d A B w ∨ Gram x y d A B (-w) := by
  have hl := axial_projection hx hd ha
  have hr := axial_projection (ho.nx ▸ hx) hw hb
  rw [ho.nx,hd,←hw] at hl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hl.symm.trans hr) with he|he
  · exact Or.inl (ho.axial hx hd hw ha he)
  exact Or.inr (ho.axial hx hd (by rw [norm_neg,hw]) ha (by rw [inner_neg_right,he]))

theorem Sight.seven_gram (j : Sight M (M.energyOf P V) D f s d)
    (k : Sight M (M.energyOf Q W) F g t w)
    (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (mt : Matches (inertiaAt M f) s (inertiaAt M g) t)
    (hs : spinSquare M Q W=spinSquare M P V)
    (ha : aspect (jacobi M f s) d=aspect (jacobi M g t) w)
    (hz : spinSquare M P V=0 ∨ aspect (jacobi M f s) d=2) :
    Picture M f g s t d w ∨ Picture M f g s t d (-w) := by
  have ho := j.outer_gram k.toSite H K mt hs
  rcases hz with hz|hz
  · exact ho.unoriented j.radius_pos (j.radial_equality H hz) (j.unit.trans k.unit.symm) ha
  exact ho.line j.radius_pos j.unit k.unit hz (ha.symm.trans hz)

end ThreeBody.Space.Tidal.LongRange.Impact
