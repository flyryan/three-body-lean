module

public import ThreeBody.SpaceNewtonTightInfluence

/-! # Apply the quartic comparison over the full closed panel. -/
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

variable {a b c l r : ℝ}

variable (hg : Valid L δ B₀ g) (hl : L.Matches M₀) (hn : Nearby L δ M)

lemma initial_bound (hb : Holds B₀ F) (hs : 0 < g.scale) :
    ‖positionError F g.path B₀.time g.span 0‖ < ((g.qStart B₀+1/g.scale:ℚ):ℝ) := by
  have hu := hb.position g.scale g.pos
  simp only [positionError,mul_zero,add_zero]
  rw [Rat.cast_add]
  exact lt_of_le_of_lt hu (lt_add_of_pos_right _ (Rat.cast_pos.mpr (by positivity)))

include hg hl hn
theorem Valid.estimates (H : Dynamics M F) (hb : Holds B₀ F) (hx : x ∈ Icc (0:ℝ) 1) :
    let f := positionError F g.path B₀.time g.span
    let v := velocityError F g.tangent B₀.time g.span
    let w := forceError M F g.second B₀.time g.span
    ‖f x‖ < (g.dq:ℝ) ∧ ‖v x‖ ≤ |(g.span:ℝ)| * g.dv ∧ ‖w x‖ ≤ |(g.span:ℝ)| * g.dv := by
  let p := price L δ B₀ g (squares g)
  have he : Budget p g := hg.fits.budget
  let f := positionError F g.path B₀.time g.span
  let v := velocityError F g.tangent B₀.time g.span
  let w := forceError M F g.second B₀.time g.span
  have hf : Continuous f := by
    have ht : Continuous g.path := continuous_iff_continuousAt.mpr
      (fun z => (curve_deriv g.scale g.pos z).continuousAt)
    exact (H.cont.comp (show Continuous (fun y : ℝ => (B₀.time:ℝ) + g.span*y) by
      fun_prop)).sub ht
  have h₀ : ‖f 0‖ < (p.a:ℝ) := initial_bound hb hg.scale
  have h₁ : ‖v 0‖ ≤ (p.b:ℝ) := by
    simp only [v,velocityError,mul_zero,add_zero]
    exact hb.velocity g.scale hg.span.ne' _
  have h₂ : ∀ y ∈ Icc (0:ℝ) 1, ‖f y‖ ≤ height p.a p.b p.c p.d p.e y →
      HasDerivAt f (v y) y ∧ HasDerivAt v (w y) y ∧ ‖w y‖ ≤ (p.error:ℝ)+p.slope*‖f y‖ :=
    fun _ hy hz => hg.derivatives hl hn H hy
      (hz.trans ((he.limit.height_le hy).trans he.pos))
  obtain ⟨hq,hv⟩ := he.limit.compare hf h₀ h₁ h₂ hx
  have hp := hq.trans_le ((he.limit.height_le hx).trans he.pos)
  exact ⟨hp,hv.trans ((he.limit.pace_le hx).trans he.vel),
    (h₂ x hx hq.le).2.2.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left hp.le he.limit.lip) _).trans he.acc)⟩

theorem Valid.cover (H : Dynamics M F) (hb : Holds B₀ F) : Covered g B₀ F := by
  intro x hx
  obtain ⟨hp,hv,_⟩ := hg.estimates hl hn H hb hx
  refine ⟨hg.apart hx hp.le,hp,?_⟩
  have hh : (g.span:ℝ) ≠ 0 := by exact_mod_cast hg.span.ne'
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hh)
  rw [←Real.norm_eq_abs,←norm_smul,smul_sub,smul_inv_smul₀ hh]
  exact hv

end Tight

end Newton

end ThreeBody.Space
