module

public import ThreeBody.SpaceNewtonRibbonBudget

/-! # Uniform control on a true Newtonian panel for every real parameter -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}

structure Tube (C : Setup) (b : Anchor) (g : Sheet) (r : Bill)
    (M : Masses) (x : ℝ) (F : ℝ → Triple3) (t : ℝ) : Prop where
  position : ‖positionError F (g.run C.size x) (b.time C.size x)
    (timeValue C.size g.span x) t‖ < (r.dq:ℝ)
  velocity : ‖velocityError F (g.speed C.size x) (b.time C.size x)
    (timeValue C.size g.span x) t‖ ≤ (g.short C.size:ℝ) * r.dv
  acceleration : ‖forceError M F (g.bend C.size x) (b.time C.size x)
    (timeValue C.size g.span x) t‖ ≤ (g.short C.size:ℝ) * r.dv

variable (hg : Paid C b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (H : Dynamics M F)
  (hx : |x| ≤ 1) (hb : At C.size b₁ x F)
include hg hl hn H hx hb

theorem Paid.tube (ht : t ∈ Icc (0:ℝ) 1) : Tube C b₁ g r₁ M x F t := by
  let p := price C b₁ g
  obtain ⟨he,eu,ev,ew⟩ := hg.bounds
  let s := b₁.time C.size x
  let h := timeValue C.size g.span x
  let f := positionError F (g.run C.size x) s h
  let v := velocityError F (g.speed C.size x) s h
  let w := forceError M F (g.bend C.size x) s h
  have hf : Continuous f := by
    have hc : Continuous (g.run C.size x) := continuous_iff_continuousAt.mpr
      (fun z => (atTime_deriv C.size g.position x z).continuousAt)
    exact (H.cont.comp (show Continuous (fun y : ℝ => s+h*y) by fun_prop)).sub hc
  have h₀ : ‖f 0‖ < (p.a:ℝ) := hb.startq hg.fence.size g hx
  have h₁ : ‖v 0‖ ≤ (p.b:ℝ) := hb.startv hg.fence.size hg.den g hx
  have h₂ : ∀ y ∈ Icc (0:ℝ) 1, ‖f y‖ ≤ Tight.height p.a p.b p.c p.d p.e y →
      HasDerivAt f (v y) y ∧ HasDerivAt v (w y) y ∧ ‖w y‖ ≤ (p.error:ℝ)+p.slope*‖f y‖ :=
    fun _ hy hz => hg.fence.derivatives hl hn H hx (in_unit hy)
      (hz.trans ((he.height_le hy).trans eu))
  obtain ⟨hq,hv⟩ := he.compare hf h₀ h₁ h₂ ht
  have hp := hq.trans_le ((he.height_le ht).trans eu)
  exact ⟨hp,hv.trans ((he.pace_le ht).trans ev),
    (h₂ t ht hq.le).2.2.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left hp.le he.lip) _).trans ew)⟩

theorem Paid.apart (ht : t ∈ Icc (0:ℝ) 1) :
    Apart (F (b₁.time C.size x + timeValue C.size g.span x*t)) C.away :=
  hg.fence.apart hx (in_unit ht) (hg.tube hl hn H hx hb ht).position.le

theorem Paid.full (hs : s ∈ Icc (b₁.time C.size x) ((b₁.after g r₁.dq r₁.dv).time C.size x)) :
    Apart (F s) C.away := by
  have hh := hg.fence.span_pos hx
  let t := (s-b₁.time C.size x) / timeValue C.size g.span x
  have ht : t ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hs.1) hh.le, (div_le_one hh).mpr ?_⟩
    have hh' := hs.2
    rw [time_advance] at hh'
    linarith
  have hu := hg.apart hl hn H hx hb ht
  unfold t at hu
  rwa [mul_div_cancel₀ _ hh.ne', add_sub_cancel] at hu

theorem Paid.next : At C.size (b₁.after g r₁.dq r₁.dv) x F := by
  have hp := hg.fence.span_pos hx
  have hr : 0 < (C.size:ℝ) := by exact_mod_cast hg.fence.size
  have hv : 0 < ev g.span x := (div_pos_iff_of_pos_right hr).mp hp
  have hh := hg.tube hl hn H hx hb (right_mem_Icc.mpr zero_le_one)
  constructor
  · have he := hh.position.le
    rw [positionError,mul_one,Sheet.run,atTime,net_right] at he
    rw [time_advance]
    exact he
  · have he := hh.velocity
    rw [velocityError,mul_one,Sheet.speed,atTime,net_right] at he
    rw [time_advance]
    apply le_of_mul_le_mul_left _ hp
    have hd : 0 ≤ (r₁.dv:ℝ) := by exact_mod_cast hg.dv
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hg.fence.clock hx).1 hd)
    rw [← Real.norm_of_nonneg hp.le,← norm_smul,smul_sub]
    have he' : timeValue C.size g.span x • (b₁.after g r₁.dq r₁.dv).rate x =
        (C.size:ℝ)⁻¹ • lines (atEnd (nextTime g.position)) x := by
      rw [Anchor.rate,smul_smul,timeValue]
      change (ev g.span x / C.size * (ev g.span x)⁻¹) • _ = _
      rw [div_eq_inv_mul,mul_assoc,mul_inv_cancel₀ hv.ne',mul_one]
      rfl
    rw [he',Real.norm_of_nonneg hp.le]
    exact he

end Ribbon

end Newton

end ThreeBody.Space
