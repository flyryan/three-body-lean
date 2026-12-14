module

public import ThreeBody.SpaceNewtonRibbonTarget

/-! # Validate both predictions at a unique true close-approach minimum -/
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

structure Target.Meets (R : ℕ) (p : Target) (F : ℝ → Triple3) (x t : ℝ) : Prop where
  visit : Visit F p.label t
  time : |t-timeValue R p.time x| ≤ p.et
  dist : |distance F p.label t - timeValue R p.dist x| ≤ p.ed

variable {b : Monitor} {p₀ : Target} {h₀ h₁ : ℚ}

namespace Monitor.Resolved
variable (hb : b.Resolved M F p₀.label s h x)
  (hc : b.Hit p₀ h₀ h₁) (hl : 0 < (h₀:ℝ)) (hd : (h₀:ℝ) ≤ h) (hu : h ≤ (h₁:ℝ))

include hb hc hd hu in
lemma bracket :
    ∃ t ∈ Ioo (0:ℝ) 1, ray F p₀.label s h t = 0 ∧ |t-1/2| < p₀.et/h := by
  have he : 0 < (p₀.et:ℝ) := by exact_mod_cast hc.2.1
  have h₂ := (Rat.cast_lt (K:=ℝ)).mpr hc.2.2.1
  have h₃ := (Rat.cast_lt (K:=ℝ)).mpr hc.2.2.2.1
  push_cast at h₂ h₃
  have hh := hb.1.forward
  refine zero_near hb.1.law (fun _ ht => hb.lower hc.1 ht)
    (div_pos he hh) ((div_lt_iff₀ hh).mpr (by linarith)) hb.mid ?_
  rw [← mul_div_assoc,lt_div_iff₀ hh]
  exact (mul_le_mul_of_nonneg_left hu ((abs_nonneg _).trans hb.mid)).trans_lt h₃

include hb hc hl hd in
lemma distance_at (ht : t ∈ Ioo (0:ℝ) 1) (hz : ray F p₀.label s h t = 0)
    (he : |t-1/2| < p₀.et/h) :
    |‖approach F p₀.label s h t‖ - timeValue b.size p₀.dist x| ≤ p₀.ed := by
  have he' : 0 ≤ (p₀.et:ℝ) := by exact_mod_cast hc.2.1.le
  have hh := he.le.trans (div_le_div₀ he' le_rfl hl hd)
  have hs := distance_shift hb.1.law (hb.rising hc.1) (Ioo_subset_Icc_self ht) hz
    hb.mid hh hb.2 (hb.1.floor _ midpoint)
  have hu' := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.2.1
  rw [Monitor.budget,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,
    Rat.cast_div] at hu'
  exact ((abs_sub_le _ _ _).trans (add_le_add hs (hb.range p₀))).trans hu'

include hb hc hl hd hu
theorem locate (hs : timeValue b.size p₀.time x = s + h*(1/2)) :
    ∃ t ∈ Ioo (0:ℝ) 1, p₀.Meets b.size F x (s+h*t) ∧
      ∀ u ∈ Icc (0:ℝ) 1, Visit F p₀.label (s+h*u) → u = t := by
  obtain ⟨t,ht,hz,he⟩ := hb.bracket hc hd hu
  have hd' := hb.distance_at hc hl hd ht hz he
  have hp := hb.1.forward
  have hw := hb.rising hc.1
  have hc' := (Rat.cast_lt (K:=ℝ)).mpr hc.2.2.2.2.2
  push_cast at hc'
  have hd₀ : timeValue b.size p₀.dist x ≤ (cost p₀.dist:ℝ)/b.size :=
    div_le_div_of_nonneg_right ((le_abs_self _).trans (eval_cost _ hb.1.parameter)) (by positivity)
  have hnear : ‖approach F p₀.label s h t‖ < 3/5 := by linarith only [hd₀,(abs_le.mp hd').2,hc']
  refine ⟨t,ht,⟨⟨hnear, (shift_min hp.ne').mp (hb.1.law.smallest hw ht hz)⟩,?_,hd'⟩,?_⟩
  · rw [hs,show s+h*t-(s+h*(1/2)) = (t-1/2)*h by ring,abs_mul,abs_of_pos hp]
    exact ((lt_div_iff₀ hp).mp he).le
  intro u hu' hv
  have hz' := hb.1.law.zero hu' ((shift_min hp.ne').mpr hv.2)
  exact hw.injOn hu' (Ioo_subset_Icc_self ht) (hz'.trans hz.symm)

end Monitor.Resolved

def quiet (C : Setup) (g : Sheet) (r : Bill) : Bool :=
  allPairs fun i => decide ((monitor C g r i).Miss)

def confirmed (C : Setup) (b : Anchor) (g : Sheet) (r : Bill) (p : Target) : Bool :=
  decide (p.sync b g ∧ (monitor C g r p.label).Hit p (g.short C.size) (g.long C.size)) &&
    allPairs (fun i => decide (p.label = i ∨ (monitor C g r i).Miss))

lemma affine_inside (hh : 0 < h) (hu : z ∈ Icc s (s+h)) :
    ∃ u ∈ Icc (0:ℝ) 1, s+h*u = z := by
  refine ⟨(z-s)/h, ⟨div_nonneg (sub_nonneg.mpr hu.1) hh.le,
    (div_le_one hh).mpr (by linarith [hu.2])⟩,?_⟩
  rw [mul_div_cancel₀ _ hh.ne',add_sub_cancel]

end Ribbon

end Newton

end ThreeBody.Space
