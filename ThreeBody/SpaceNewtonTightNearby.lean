module

public import ThreeBody.SpaceNewtonTightCompare
public import ThreeBody.SpaceNewtonSurfacePhysical

/-! # Perturbing all three gravitational parameters independently. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Tight
variable {i₀ i₁ j₀ j₁ q₀ q₁ q₂ q₃ q₄ C D₀ : ℝ}

open Local
variable {M₀ : Masses} {L : Law} {g : Panel} {δ ε γ eQ eV T : ℚ}
  {gs : List Panel} {ms : List Report} {B₀ B₁ : Box} {R : ℕ}
  {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Surface.Ports}

def Nearby (L : Law) (δ : ℚ) (M : Masses) : Prop :=
  |M.G*M.m₁ - (L.a:ℝ)| ≤ (δ:ℝ) ∧ |M.G*M.m₂ - (L.b:ℝ)| ≤ (δ:ℝ) ∧
  |M.G*M.m₃ - (L.c:ℝ)| ≤ (δ:ℝ)

lemma same (hl : L.Matches M) : Nearby L 0 M := by
  simp [Nearby,hl.1,hl.2.1,hl.2.2]

lemma pull_size (hd : 0 < d) (hu : d ≤ ‖u‖) : ‖pull u‖ ≤ 1/d^2 := by
  rw [invert_pull,norm_smul,Real.norm_of_nonneg (by positivity),
    invert_size (hd.trans_le hu),←pow_two,inv_pow,one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le hu 2)

lemma weighted (hd : 0 < d) (hu : d ≤ ‖u‖) (ha : |x| ≤ y) :
    ‖x • pull u‖ ≤ y/d^2 := by
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul ha (pull_size hd hu) (norm_nonneg _) ((abs_nonneg _).trans ha)).trans_eq
    (by ring)

lemma change_law (M M₀ : Masses) (P : Triple3) :
    M.accel P - M₀.accel P =
      let a := M.G*M.m₁-M₀.G*M₀.m₁
      let b := M.G*M.m₂-M₀.G*M₀.m₂
      let c := M.G*M.m₃-M₀.G*M₀.m₃
      (b • (pulls P).1 + c • (pulls P).2.2,
       c • (pulls P).2.1 - a • (pulls P).1,
       -(a • (pulls P).2.2) - b • (pulls P).2.1) := by
  change gravity M (pulls P) - gravity M₀ (pulls P) = _
  simp only [gravity,Prod.mk_sub_mk]
  congr 1
  · module
  congr 1 <;> module

theorem Nearby.accel (hn : Nearby L δ M) (hl : L.Matches M₀)
    (hd : 0 < d) (hp : Apart P d) :
    ‖M.accel P - M₀.accel P‖ ≤ 2*(δ:ℝ)/d^2 := by
  unfold Nearby at hn
  rw [hl.1,hl.2.1,hl.2.2] at hn
  rw [change_law,show 2*(δ:ℝ)/d^2 = (δ:ℝ)/d^2+δ/d^2 by ring]
  apply join_bound
  · exact (norm_add_le _ _).trans (add_le_add
      (weighted hd hp.1 hn.2.1) (weighted hd hp.2.2 hn.2.2))
  · exact (norm_sub_le _ _).trans (add_le_add
      (weighted hd hp.2.1 hn.2.2) (weighted hd hp.1 hn.1))
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact add_le_add (weighted hd hp.2.2 hn.1) (weighted hd hp.2.1 hn.2.1)

end Tight

end Newton

end ThreeBody.Space
