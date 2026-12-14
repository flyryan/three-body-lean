module

public import ThreeBody.SpaceNewtonRadixMotion

/-! # Check inverse-cube forces away from collisions using quadratic identities. -/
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

lemma optic_bound (hs : 0 < g.scale) {u₀ : Word} (hb : g.spec.Safe) (hv : u₀.Valid g.spec)
    (hc : (u₀.code g.spec).mass ≤ g.scale) (ht : |t| ≤ 1) :
    |g.optic u₀ t| ≤ 1 := by
  have hr : 0 < (g.scale:ℝ) := by exact_mod_cast hs
  rw [optic,abs_div,abs_of_pos hr,div_le_one hr]
  exact (hv.bound hb ht).trans (by exact_mod_cast hc)

lemma optic_low {u₀ : Word} (hb : g.spec.Safe) (hv : u₀.Valid g.spec) (ht : |t| ≤ 1) :
    (g.lower u₀:ℝ) ≤ g.optic u₀ t := by
  rw [lower,optic,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  exact div_le_div_of_nonneg_right (hv.lower hb ht) (by positivity)

variable (hg : Paid L γ a₀ g)
include hg

lemma Paid.area_scale (i : Pair) (t : ℝ) :
    ‖edge i (read9 g.spec g.q t)‖^2 - (pick i g.uvw).1.eval g.spec t ^2 =
    (g.scale:ℝ)^2 * (‖edge i (g.path t)‖^2 - g.optic (pick i g.uvw).1 t ^2) := by
  have hs : 0 < (g.scale:ℝ) := by exact_mod_cast hg.scale_pos
  rw [path,path9,optic,edge_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp

lemma Paid.optic_errors (i : Pair) (ht : |t| ≤ 1) :
    let f := pick i g.uvw
    let D₀ := g.optic f.1 t
    let r := g.optic f.2.1 t
    let a := g.optic f.2.2 t
    let e := (g.error:ℝ)
    |‖edge i (g.path t)‖^2-D₀^2| ≤ e ∧
    |D₀*r-g.span| ≤ e ∧ |D₀*a-r^2| ≤ e := by
  dsimp only
  have hs : 0 < (g.scale:ℝ) := by exact_mod_cast hg.scale_pos
  have hx : |(0:ℝ)| ≤ 1 := by norm_num
  have hh := hg.lens i
  have h₀ := All3.pick hg.optics i
  have hu := h₀.1.says hg.spec t
  have hv := h₀.2.1.says hg.spec t
  have hw := h₀.2.2.says hg.spec t
  simp only [Lens.test,Bool.and_eq_true,map3] at hh
  refine ⟨scaled_test hg.scale_pos hg.chart_pos hx ht
    ((hg.edge_code i t).square.minus hu.sq) hh.1.1 (hg.area_scale i t),?_,?_⟩
  · refine scaled_test hg.scale_pos hg.chart_pos hx ht
      ((hu.prod hv).minus ((g.clock t).times g.scale)) hh.1.2 ?_
    rw [optic,optic,span,Int.cast_natCast,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    field_simp
  · refine scaled_test hg.scale_pos hg.chart_pos hx ht
      ((hu.prod hw).minus hv.sq) hh.2 ?_
    rw [optic,optic,optic]
    field_simp

theorem Paid.one (hγ : 0 < γ) (i : Pair) (ht : |t| ≤ 1) :
    (g.guard (pick i g.uvw).1:ℝ) + 2*g.dq ≤ ‖edge i (g.path t)‖ ∧
    ‖(g.span:ℝ)^2 • pull (edge i (g.path t)) - pick i (g.drive t)‖ ≤
      (charge g.error γ:ℝ) := by
  obtain ⟨hs,hk,hv,hw⟩ := hg.floors.pick i
  have hb := All3.pick hg.optics i
  have hd' : 0 < (γ:ℝ) := by exact_mod_cast hγ
  have he' := dq_nn g
  have hs' : (γ:ℝ) ≤ g.guard (pick i g.uvw).1 := by exact_mod_cast hs
  obtain ⟨h₁,h₂,h₃⟩ := hg.optic_errors i ht
  have hm := (Rat.cast_le.mpr hk : (_:ℝ) ≤ _).trans (optic_low hg.spec hb.1 ht)
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] at hm
  have hε : 0 ≤ (g.error:ℝ) := (abs_nonneg _).trans h₁
  have hpos : 0 ≤ (g.error:ℝ)/γ := by positivity
  have hv' := distance_error hd' (by linarith only [hm,he',hs',hpos]) h₁
  have hu : (g.guard (pick i g.uvw).1:ℝ)+2*g.dq ≤ ‖edge i (g.path t)‖ := by
    linarith only [hm,(abs_le.mp hv').1]
  refine ⟨hu,?_⟩
  rw [drive_eq,charge]
  push_cast
  exact pole_error hd' (by linarith only [hs',hu,he']) hg.span_bound hv'
    (optic_bound hg.scale_pos hg.spec hb.2.1 hv ht)
    (optic_bound hg.scale_pos hg.spec hb.2.2 hw ht) h₂ h₃

end Tile

end Radix

end Newton

end ThreeBody.Space
