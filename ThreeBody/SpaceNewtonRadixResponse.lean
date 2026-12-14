module

public import ThreeBody.SpaceNewtonRadixPole

/-! # Attachment of the three inverse-distance checks to the actual Newton force. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Radix
open Ribbon Finset
variable {p n m a b i j l w k : ℕ} {f g : ℕ → ℕ}

namespace Tile
open Local Search
variable {g : Tile} {L : Law} {J : Whole} {a₀ a₁ : Box} {γ : ℚ} {r : Bodies Word}

lemma growth_eq (hl : L.Matches M) (g : Tile) :
    (g.growth L:ℝ) = (g.span:ℝ)^2 *
      Tight.growth M (g.guard g.uvw.1.1) (g.guard g.uvw.2.1.1)
        (g.guard g.uvw.2.2.1) := by
  simp only [growth,Tight.growth,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_div,
    Rat.cast_add,Rat.cast_max,hl.1,hl.2.1,hl.2.2]

variable (hg : Paid L γ a₀ g) (hγ : 0 < γ) (hl : L.Matches M)
include hg

lemma Paid.floor (i : Pair) : (γ:ℝ) ≤ g.guard (pick i g.uvw).1 :=
  Rat.cast_le.mpr (hg.floors.pick i).floor

include hγ

lemma Paid.separated (ht : |t| ≤ 1) :
    Tight.Separated (g.path t)
      ((g.guard g.uvw.1.1:ℝ)+2*g.dq)
      ((g.guard g.uvw.2.1.1:ℝ)+2*g.dq)
      ((g.guard g.uvw.2.2.1:ℝ)+2*g.dq) :=
  ⟨(hg.one hγ .ab ht).1,(hg.one hγ .bc ht).1,(hg.one hγ .ac ht).1⟩

lemma Paid.apart (ht : |t| ≤ 1) (hp : ‖P - g.path t‖ ≤ (g.dq:ℝ)) :
    Apart P γ := by
  have hs := (hg.separated hγ ht).transfer hp
  exact ⟨(hg.floor .ab).trans hs.ab,(hg.floor .bc).trans hs.bc,(hg.floor .ac).trans hs.ac⟩

lemma Paid.force (ht : |t| ≤ 1) :
    ‖(g.span:ℝ)^2 • pulls (g.path t) - g.drive t‖ ≤
      (charge g.error γ:ℝ) :=
  join_bound (hg.one hγ .ab ht).2 (hg.one hγ .bc ht).2 (hg.one hγ .ac ht).2

include hl

lemma Paid.influence (ht : |t| ≤ 1) (hp : ‖P - g.path t‖ ≤ (g.dq:ℝ)) :
    (g.span:ℝ)^2 * ‖M.accel P - M.accel (g.path t)‖ ≤
      (g.growth L:ℝ) * ‖P-g.path t‖ := by
  have hs := hg.separated hγ ht
  have hpos : 0 < (γ:ℝ) := Rat.cast_pos.mpr hγ
  rw [growth_eq hl, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Tight.accel_response M
    (hpos.trans_le (hg.floor .ab)) (hpos.trans_le (hg.floor .bc))
    (hpos.trans_le (hg.floor .ac)) (hs.transfer hp) (hs.relax (dq_nn g))) (sq_nonneg _)

lemma Paid.residual (ht : |t| ≤ 1) :
    ‖(g.span:ℝ)^2 • M.accel (g.path t) - g.accelPath t‖ ≤
      (g.expense L γ:ℝ) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gravity M (g.drive t)) _).trans ?_
  rw [expense,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,
    add_comm _ (L.total * _ : ℝ)]
  refine add_le_add ?_ (hg.linear_cost hl ht)
  rw [hl.sum]
  have hh := gravity_lip M (hg.force hγ ht)
  rw [gravity_smul] at hh
  exact hh

theorem Paid.response (ht : |t| ≤ 1) (hp : ‖P - g.path t‖ ≤ (g.dq:ℝ)) :
    ‖(g.span:ℝ)^2 • M.accel P - g.accelPath t‖ ≤
      (g.expense L γ:ℝ) + g.growth L * ‖P - g.path t‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((g.span:ℝ)^2 • M.accel (g.path t)) _).trans ?_
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg (sq_nonneg _),add_comm (g.expense L γ:ℝ)]
  exact add_le_add (hg.influence hγ hl ht hp) (hg.residual hγ hl ht)

theorem Paid.derivatives (H : Dynamics M F) (ht : |t| ≤ 1)
    (hp : ‖positionError F g.path s g.span t‖ ≤ (g.dq:ℝ)) :
    let f := positionError F g.path s g.span
    let v := velocityError F g.speedPath s g.span
    let w := forceError M F g.accelPath s g.span
    HasDerivAt f (v t) t ∧ HasDerivAt v (w t) t ∧
      ‖w t‖ ≤ (g.expense L γ:ℝ) + g.growth L * ‖f t‖ := by
  have hh : 0 < (γ:ℝ) := Rat.cast_pos.mpr hγ
  obtain ⟨hq,hv⟩ := H.laws _ ((hg.apart hγ ht hp).ordinary hh)
  refine ⟨(hq.scomp t (aff_deriv _ _ _)).sub (hg.dq_dt t),?_,hg.response hγ hl ht hp⟩
  have ha := ((hv.scomp t (aff_deriv s g.span t)).const_smul (g.span:ℝ)).sub (hg.dv_dt t)
  rw [smul_smul,← sq] at ha
  exact ha

end Tile

end Radix

end Newton

end ThreeBody.Space
