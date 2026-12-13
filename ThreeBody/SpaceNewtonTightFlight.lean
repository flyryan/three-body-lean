module

public import ThreeBody.SpaceNewtonTightStep

/-! # A checked comparison certifies existence, position, velocity and acceleration. -/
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

variable (H : MaximalFlight M Q V D F) (hb : At B₀ D F)
include hg hl hn H hb

theorem Valid.here (hx : x ∈ Icc (0:ℝ) 1) :
    let t := (B₀.time:ℝ) + g.span*x
    t ∈ D ∧ Apart (F t) g.gap ∧ ‖F t - g.path x‖ < (g.dq:ℝ) ∧
      ‖(g.span:ℝ) • deriv F t - g.tangent x‖ ≤ |(g.span:ℝ)| * g.dv ∧
      ‖(g.span:ℝ)^2 • M.accel (F t) - g.second x‖ ≤ |(g.span:ℝ)| * g.dv := by
  obtain ⟨hq,hv,ha⟩ := hg.estimates hl hn (dynamics H) (hb.auxiliary H) hx
  have hd := hg.apart hx hq.le
  have ht := inside_of_apart (hd.ordinary (by exact_mod_cast hg.gap))
  have he := inside H ht
  unfold positionError at hq
  unfold velocityError at hv
  unfold forceError at ha
  rw [←he.eq_of_nhds] at hq hd ha
  rw [←he.deriv_eq] at hv
  exact ⟨ht,hd,hq,hv,ha⟩

theorem Valid.next : At (g.after B₀) D F := by
  have hz := hg.here hl hn H hb (right_mem_Icc.mpr zero_le_one)
  simp only [mul_one] at hz
  have hm : ((g.after B₀).time:ℝ) ∈ D := by
    simpa only [Panel.after,Rat.cast_add] using hz.1
  refine ⟨hm,?_,?_⟩
  · simp only [Panel.after,Rat.cast_add]
    exact hz.2.1.ordinary (by exact_mod_cast hg.gap)
  have he := (hg.cover hl hn (dynamics H) (hb.auxiliary H)).finish
  have ht := inside H hm
  rwa [Holds,ht.eq_of_nhds,ht.deriv_eq]

theorem Valid.slice : Surface.Slice F B₀ g := by
  have he := fun x hx => hg.here hl hn H hb (x := x) hx
  refine ⟨fun _ hx => (he _ hx).2.1,?_⟩
  intro i
  have ho (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :=
    ((H.flight.laws _ (he x hx).1).regular
      ((he x hx).2.1.ordinary (by exact_mod_cast hg.gap))).2
  refine ⟨measuredVelocity F i B₀.time g.span, measuredAccel M F i B₀.time g.span,
    ⟨?_,?_⟩,hg.scale,?_,?_,?_,?_⟩
  · intro x hx
    exact edge_deriv i ((ho x hx).1.hasDerivAt.scomp x (aff_deriv _ _ _))
  · intro x hx
    have ha := ((ho x hx).2.scomp x (aff_deriv _ _ _)).const_smul (g.span:ℝ)
    rw [smul_smul,←sq] at ha
    exact edge_deriv i ha
  · intro x
    simp only [track,fitted_eq]
    exact edge_deriv i (curve_deriv _ _ _)
  · intro x hx
    simp only [track,fitted_eq,Rat.cast_mul,Rat.cast_ofNat]
    exact edge_error i (he x hx).2.2.1.le
  · intro x hx
    simp only [track,fitted_eq,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_abs]
    exact edge_error i (he x hx).2.2.2.1
  intro x hx
  simp only [track,fitted_eq,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_abs]
  exact edge_error i (he x hx).2.2.2.2

end Tight

end Newton

end ThreeBody.Space
