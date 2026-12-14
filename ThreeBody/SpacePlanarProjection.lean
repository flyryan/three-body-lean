module

public import ThreeBody.SpacePlanarTransfer

/-! # The planar orbit and its open-interval uniqueness. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau.Planar

open Seven (initial masses)
variable {D : Set ℝ} {Q V : Triple3} {F : ℝ → Triple3} {s t : ℝ}

def drop (F : ℝ → Triple3) := fun s => three forgetZ (F s)

lemma fixed (h : Permanent initial 0 F) (t : ℝ) : three mirror (F t) = F t := by
  have hm : Motion initial 0 univ F := h.newton
  have hh := hm.change isOpen_univ (mem_univ 0) mirror mirror_norm
  have hi : three mirror initial = initial := by rw [←inset]; exact plane_fixed start
  rw [hi,map_zero] at hh
  exact h.unique (G:=fun s => three mirror (F s)) isOpen_univ isPreconnected_univ (mem_univ 0) hh (mem_univ t)

lemma recover (h : Permanent initial 0 F) (t : ℝ) : three includeXY (drop F t) = F t :=
  retract_fixed _ (fixed h t)

lemma velocity (h : Permanent initial 0 F) (t : ℝ) :
    HasDerivAt (drop F) (three forgetZ (deriv F t)) t :=
  (three forgetZ).hasFDerivAt.comp_hasDerivAt t (h.newton.2.2 t (mem_univ _)).1

theorem motion (h : Permanent initial 0 F) : Motion start 0 univ (drop F) := by
  refine ⟨?_,?_,?_⟩
  · rw [drop,h.newton.1,←inset,retract_point]
  · rw [(velocity h 0).deriv,h.newton.2.1,map_zero]
  intro t _
  have he : deriv (drop F) = three forgetZ ∘ deriv F :=
    funext fun s => (velocity h s).deriv
  refine ⟨(velocity h t).differentiableAt.hasDerivAt,?_⟩
  have hd := (three forgetZ).hasFDerivAt.comp_hasDerivAt t (h.newton.2.2 t (mem_univ _)).2
  rw [←recover h t,←map_force includeXY embed_norm,retract_point] at hd
  rw [he]
  exact hd

theorem agrees (h : Permanent initial 0 F) {g : ℝ → State} (ho : IsOpen D)
    (hc : IsPreconnected D) (hz : 0 ∈ D) (hg : Motion start 0 D g) :
    EqOn g (drop F) D := by
  have hi := hg.change ho hz includeXY embed_norm
  rw [inset,map_zero] at hi
  intro u hu
  have hh := h.unique (G:=fun s => three includeXY (g s)) ho hc hz hi hu
  exact (retract_point (g u)).symm.trans (congrArg (three forgetZ) hh)

def radius (p : State) := ‖p.2.2-p.2.1‖
def distance (p : State) := ‖p.1-(1/9:ℝ) • ((4:ℝ) • p.2.1+(5:ℝ) • p.2.2)‖

lemma dist_eq (p : State) : distance p = ‖away (three includeXY p)‖ := by
  rw [distance,away,three_ap,←map_smul includeXY,←map_smul includeXY,
    ←map_add,←map_smul,←map_sub,embed_norm]

lemma rad_eq (p : State) : radius p = ‖pair (three includeXY p)‖ := by
  rw [radius,pair,three_ap,←map_sub,embed_norm]

lemma separation (h : Permanent initial 0 F) (t : ℝ) :
    1/2500 ≤ ‖(drop F t).2.1-(drop F t).1‖ ∧ 1/2500 ≤ ‖(drop F t).2.2-(drop F t).2.1‖ ∧
    1/2500 ≤ ‖(drop F t).2.2-(drop F t).1‖ := by
  have hc := h.clearance t
  rw [←recover h t,Newton.Apart,three_ap] at hc
  simpa only [←map_sub,embed_norm] using hc

end Burrau.Planar

end ThreeBody.Space
