module

public import ThreeBody.SpatialSmoothData

/-! # A smooth force law through contacts of the inner pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

@[local fun_prop] lemma inner_rule {x y : Data → E} {d : Data}
    (h : ContDiffAt ℝ 1 x d) (g : ContDiffAt ℝ 1 y d) :
    ContDiffAt ℝ 1 (fun z => ⟪x z,y z⟫) d := h.inner ℝ g

@[local fun_prop] lemma component_rule {x : Data → E} {d : Data} (i : Fin 3)
    (h : ContDiffAt ℝ 1 x d) :
    ContDiffAt ℝ 1 (fun z => x z i) d :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.contDiffAt.comp d h

lemma smooth_with (d : Data) {f g : Data → E}
    (hf : ContDiffAt ℝ 1 f d) (hg : ContDiffAt ℝ 1 g d) :
    ContDiffAt ℝ 1 (fieldWith f g) d := by
  unfold fieldWith pack reaction
  dsimp only
  fun_prop

lemma node_nonzero (G : Sweep p k) (hs : 0 ≤ s) (ha : |a| ≤ 1) :
    node (data G s).1.2.1 (data G s).2.1.2.1 a ≠ 0 := by
  have hh : Band (runway 1 s) (G.point s) :=
    (G.trial.stream G.ray).box s hs 1 le_rfl (le_max_left _ _)
  have hx : ‖(G.point s).x‖ ≤ 2 := hh.short.trans (by norm_num)
  have ho := node_bound Tilt.axis_norm hx hh.high ha
  exact norm_pos_iff.mp (((by norm_num : (0:ℝ) < 480).trans_le hh.floor).trans_le ho)

lemma smooth_node (G : Sweep p k) (hs : 0 ≤ s) (ha : |a| ≤ 1) :
    ContDiffAt ℝ 1 (fun z : Data => pull (node z.1.2.1 z.2.1.2.1 a)) (data G s) := by
  have he := node_nonzero G hs ha
  have h : ContDiffAt ℝ 1 (fun z : Data => node z.1.2.1 z.2.1.2.1 a) (data G s) := by
    unfold node;fun_prop
  exact (((h.norm ℝ he).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr he))).smul h

theorem smooth (G : Sweep p k) (hs : 0 ≤ s) : ContDiffAt ℝ 1 field (data G s) := by
  apply smooth_with
  · exact (smooth_node G hs (a:=1/2-1) (by norm_num)).sub (smooth_node G hs (by norm_num))
  exact (contDiffAt_const (c:=(3/2:ℝ))).smul
    ((smooth_node G hs (a:=-(1/2)) (by norm_num)).add (smooth_node G hs (a:=1/2) (by norm_num)))

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
