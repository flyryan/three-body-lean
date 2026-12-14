module

public import ThreeBody.SpaceNewtonRadixEndpoint

/-! # Continuum error enclosure and continuation through each accepted interval. -/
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

variable (hg : Paid L γ a₀ g) (hγ : 0 < γ) (hl : L.Matches M)
include hg hγ hl

theorem Paid.estimates (H : Dynamics M F) (hb : Holds a₀ F) (ht : t ∈ Icc (0:ℝ) 1) :
    let f := positionError F g.path a₀.time g.span
    let v := velocityError F g.speedPath a₀.time g.span
    ‖f t‖ < (g.dq:ℝ) ∧ ‖v t‖ ≤ |(g.span:ℝ)| * g.dv := by
  let p := g.price L γ a₀
  have he : Tight.Budget p g.meter := hg.pricing.budget
  let f := positionError F g.path a₀.time g.span
  let v := velocityError F g.speedPath a₀.time g.span
  let w := forceError M F g.accelPath a₀.time g.span
  have hf : Continuous f := by
    have hc : Continuous g.path := continuous_iff_continuousAt.mpr
      (fun z => (hg.dq_dt z).continuousAt)
    exact (H.cont.comp (show Continuous (fun y : ℝ => (a₀.time:ℝ)+ g.span*y) by
      fun_prop)).sub hc
  have h₀ : ‖f 0‖ < (p.a:ℝ) := by
    simp only [f,positionError,mul_zero,add_zero]
    exact hg.position_in hb
  have h₁ : ‖v 0‖ ≤ (p.b:ℝ) := by
    simp only [v,velocityError,mul_zero,add_zero]
    exact hg.velocity_in hb
  have h₂ : ∀ y ∈ Icc (0:ℝ) 1, ‖f y‖ ≤ Tight.height p.a p.b p.c p.d p.e y →
      HasDerivAt f (v y) y ∧ HasDerivAt v (w y) y ∧ ‖w y‖ ≤ (p.error:ℝ)+p.slope*‖f y‖ :=
    fun _ hy hz => hg.derivatives hγ hl H ((abs_of_nonneg hy.1).trans_le hy.2)
      (hz.trans ((he.limit.height_le hy).trans he.pos))
  obtain ⟨hq,hv⟩ := he.limit.compare hf h₀ h₁ h₂ ht
  exact ⟨hq.trans_le ((he.limit.height_le ht).trans he.pos),
    hv.trans ((he.limit.pace_le ht).trans he.vel)⟩

variable (H : MaximalFlight M Q V D F) (hb : At a₀ D F)
include H hb

theorem Paid.here (hx : x ∈ Icc (0:ℝ) 1) :
    let t := (a₀.time:ℝ) + g.span*x
    t ∈ D ∧ Apart (F t) γ ∧ ‖F t - g.path x‖ < (g.dq:ℝ) ∧
      ‖(g.span:ℝ) • deriv F t - g.speedPath x‖ ≤ |(g.span:ℝ)| * g.dv := by
  obtain ⟨hq,hv⟩ := hg.estimates hγ hl (dynamics H) (hb.auxiliary H) hx
  have hd := hg.apart hγ ((abs_of_nonneg hx.1).trans_le hx.2) hq.le
  have ht := inside_of_apart (hd.ordinary (Rat.cast_pos.mpr hγ))
  have he := inside H ht
  unfold positionError at hq
  unfold velocityError at hv
  rw [←he.eq_of_nhds] at hq hd
  rw [←he.deriv_eq] at hv
  exact ⟨ht,hd,hq,hv⟩

theorem Paid.next : At (g.after a₀) D F := by
  have hz := hg.here hγ hl H hb (right_mem_Icc.mpr zero_le_one)
  simp only [mul_one] at hz
  have ht : 0 < (g.span:ℝ) := Rat.cast_pos.mpr hg.span_pos
  refine ⟨?_,?_,?_⟩
  · simpa only [after,Rat.cast_add] using hz.1
  · simp only [after,Rat.cast_add]
    exact hz.2.1.ordinary (Rat.cast_pos.mpr hγ)
  unfold Holds
  rw [hg.end_q,hg.end_v]
  simp only [after,Rat.cast_add]
  refine ⟨hz.2.2.1.le,?_⟩
  apply le_of_mul_le_mul_left _ (abs_pos.mpr ht.ne')
  rw [←Real.norm_eq_abs,←norm_smul,smul_sub,smul_inv_smul₀ ht.ne']
  exact hz.2.2.2

theorem Paid.course (ht : t ∈ Icc (a₀.time:ℝ) ((g.after a₀).time:ℝ)) :
    t ∈ D ∧ Apart (F t) γ := by
  have hs : 0 < (g.span:ℝ) := Rat.cast_pos.mpr hg.span_pos
  have hx : (t-a₀.time)/g.span ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr ht.1) hs.le, (div_le_iff₀ hs).mpr ?_⟩
    have hu := ht.2
    simp only [after,Rat.cast_add] at hu
    linarith
  have hh := hg.here hγ hl H hb hx
  rw [mul_div_cancel₀ _ hs.ne',add_sub_cancel] at hh
  exact ⟨hh.1,hh.2.1⟩

end Tile

end Radix

end Newton

end ThreeBody.Space
