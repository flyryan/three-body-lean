module

public import ThreeBody.SpaceNewtonSecOpen

/-! # Apply a quartic comparison scaled by the separation of the two input parameters. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

open Tight (Barrier pace)

lemma scaled_barrier {a b c e l r θ : ℝ} (h : Barrier a b c d e l r) (hp : 0 ≤ θ) :
    Barrier (a*θ) (b*θ) (c*θ) (d*θ) (e*θ) l (r*θ) := by
  refine ⟨mul_nonneg h.b0 hp,mul_nonneg h.c0 hp,mul_nonneg h.d0 hp,mul_nonneg h.e0 hp,
    h.lip,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h.c2 hp]
  · linarith only [mul_le_mul_of_nonneg_right h.c3 hp]
  linarith only [mul_le_mul_of_nonneg_right h.c4 hp]

lemma inspect {p : Tight.Price} {h K L θ : ℝ} {f v w : ℝ → Triple3}
    (he : Barrier p.a p.b p.c p.d p.e p.slope p.error)
    (hp : Tight.height p.a p.b p.c p.d p.e 1 ≤ K)
    (hv : pace p.b p.c p.d p.e 1 ≤ h*L) (hs : K ≤ 1) (ht : 0 ≤ θ)
    (hf : Continuous f) (hu : ‖f 0‖ < p.a*θ) (hw : ‖v 0‖ ≤ p.b*θ)
    (hd : ∀ u ∈ Icc (0:ℝ) 1, ‖f u‖ ≤ θ →
      HasDerivAt f (v u) u ∧ HasDerivAt v (w u) u ∧ ‖w u‖ ≤ p.error*θ+p.slope*‖f u‖)
    (hu₁ : t ∈ Icc (0:ℝ) 1) : ‖f t‖ ≤ K*θ ∧ ‖v t‖ ≤ h*L*θ := by
  have hs₁ := scaled_barrier he ht
  have hk (u : ℝ) (hu₀ : u ∈ Icc (0:ℝ) 1) :
      Tight.height (p.a*θ) (p.b*θ) (p.c*θ) (p.d*θ) (p.e*θ) u ≤ K*θ := by
    refine (hs₁.height_le hu₀).trans ?_
    unfold Tight.height at *
    linarith only [mul_le_mul_of_nonneg_right hp ht]
  have hz (u : ℝ) (hu₀ : u ∈ Icc (0:ℝ) 1) (h0 : ‖f u‖ ≤ Tight.height (p.a*θ)
      (p.b*θ) (p.c*θ) (p.d*θ) (p.e*θ) u) :=
    hd u hu₀ ((h0.trans (hk u hu₀)).trans (mul_le_of_le_one_left ht hs))
  obtain ⟨h₁,h₂⟩ := hs₁.compare hf hu hw hz hu₁
  refine ⟨h₁.le.trans (hk t hu₁), (h₂.trans (hs₁.pace_le hu₁)).trans ?_⟩
  unfold pace at *
  linarith only [mul_le_mul_of_nonneg_right hv ht]

lemma off_cont (H : Dynamics M F) (R : ℕ) (b : Anchor) (g : Sheet) (x : ℝ) :
    Continuous (off R b g x F) := by
  have hh : Continuous (g.run R x) :=
    continuous_iff_continuousAt.mpr (fun z => (atTime_deriv _ _ _ _).continuousAt)
  exact (H.cont.comp (show Continuous (fun y : ℝ => b.time R x + timeValue R g.span x*y) by
    fun_prop)).sub hh

end Ribbon.Sec

end Newton

end ThreeBody.Space
