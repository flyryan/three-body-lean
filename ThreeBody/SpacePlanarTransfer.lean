module

public import ThreeBody.SpacePlanarFrame

/-! # Transport Newton motions through a linear isometry on an open interval. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau.Planar

open Seven (initial masses)
variable {D : Set ℝ} {Q V : Triple3} {F : ℝ → Triple3} {s t : ℝ}

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def three (L : X →L[ℝ] Y) : Bodies X →L[ℝ] Bodies Y := L.prodMap (L.prodMap L)

lemma three_ap (L : X →L[ℝ] Y) (p : Bodies X) :
    three L p = (L p.1,L p.2.1,L p.2.2) := rfl

lemma map_pull (L : X →L[ℝ] Y) (hL : ∀ p, ‖L p‖ = ‖p‖) (x y : X) :
    L (pull (x-y)) = pull (L x - L y) := by
  rw [←map_sub,pull,pull,map_smul,hL]

lemma map_force (L : X →L[ℝ] Y) (hL : ∀ p, ‖L p‖ = ‖p‖) (p : Bodies X) :
    three L (masses.accel p) = masses.accel (three L p) := by
  simp only [Masses.accel,three_ap,map_smul,map_add,map_neg,map_sub,map_pull L hL]

def Motion (q v : Bodies X) (D : Set ℝ) (g : ℝ → Bodies X) : Prop :=
  g 0 = q ∧ deriv g 0 = v ∧ ∀ t ∈ D, HasDerivAt g (deriv g t) t ∧
      HasDerivAt (deriv g) (masses.accel (g t)) t

lemma Motion.change {q v : Bodies X} {g : ℝ → Bodies X}
    (h : Motion q v D g) (ho : IsOpen D) (hz : 0 ∈ D)
    (L : X →L[ℝ] Y) (hl : ∀ p, ‖L p‖ = ‖p‖) :
    Motion (three L q) (three L v) D (fun s => three L (g s)) := by
  have hd (u : ℝ) (hu : u ∈ D) :
      HasDerivAt (fun s => three L (g s)) (three L (deriv g u)) u :=
    (three L).hasFDerivAt.comp_hasDerivAt u (h.2.2 u hu).1
  refine ⟨congrArg (three L) h.1,(hd 0 hz).deriv.trans (congrArg (three L) h.2.1),?_⟩
  intro u hu
  have he : deriv (fun s => three L (g s)) =ᶠ[𝓝 u] three L ∘ deriv g :=
    (ho.eventually_mem hu).mono (fun a ha => (hd a ha).deriv)
  refine ⟨(hd u hu).differentiableAt.hasDerivAt,?_⟩
  rw [←map_force L hl]
  exact ((three L).hasFDerivAt.comp_hasDerivAt u (h.2.2 u hu).2).congr_of_eventuallyEq he

lemma inset : three includeXY start = initial := by
  rfl

lemma plane_fixed (p : State) : three mirror (three includeXY p) = three includeXY p := by
  have h (x : Point) : mirror (includeXY x) = includeXY x := by
    ext i
    fin_cases i
    · rfl
    · rfl
    change -(0:ℝ) = 0
    simp
  simp only [three_ap,h]

lemma retract_point (p : State) : three forgetZ (three includeXY p) = p := by
  simp only [three_ap,forget_include]

lemma retract_fixed (p : Triple3) (hp : three mirror p = p) :
    three includeXY (three forgetZ p) = p := by
  have hu := include_forget p.1 (congrArg Prod.fst hp)
  have hv := include_forget p.2.1 (congrArg (fun x => x.2.1) hp)
  have hw := include_forget p.2.2 (congrArg (fun x => x.2.2) hp)
  simp only [three_ap,hu,hv,hw]

end Burrau.Planar

end ThreeBody.Space
