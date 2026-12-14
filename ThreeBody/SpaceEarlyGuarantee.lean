module

public import ThreeBody.SpaceEarlySnapshot

/-! # A uniform early observation for two-sided, three-dimensional escape. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}
lemma potential_small (hr : 4736/1000 ≤ r) :
    potential r ≤ potential (4736/1000) := by
  unfold potential mean
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith only [hr])) (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith only [hr]))

theorem Snapshot.leaving (h : Snapshot P Z) : Leaving P Z := by
  have hs := h.speed
  have hd := h.distance.1
  refine ⟨h.short,by linarith only [hd],by linarith only [hs],?_,h.rotation⟩
  have hu : potential ‖away P‖ ≤ 323625/1507688 :=
    (potential_small hd).trans (by norm_num [potential,mean])
  unfold reserve
  linarith only [hu,pow_le_pow_left₀ (by norm_num) hs 2]

/-- Every solution in the box can have its own snapshot time. -/
def Arrives (D : Set ℝ) (F : ℝ → Triple3) : Prop :=
  ∃ t ∈ Icc (0:ℝ) (303/5),
    (∀ s ∈ Icc (0:ℝ) t, s ∈ D ∧ Newton.Apart (F s) (1/2500)) ∧
    Snapshot (F t) (deriv F t)

def Encloses (r : ℝ) : Prop :=
  ∀ {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3},
    Nearby r Q V → MaximalFlight masses Q V D F → Arrives D F

theorem Arrives.finite (h : Arrives D f) (hp : Nearby r Q V)
    (H : MaximalFlight masses Q V D f) : FiniteLeg D f := by
  obtain ⟨t,ht,hc,he⟩ := h
  obtain ⟨hm,hq⟩ := hc t (right_mem_Icc.mpr ht.1)
  have hl : Launch f D t :=
    ⟨⟨_,near_energy hp,H.flight⟩,hm,hq.ordinary (by norm_num),he.leaving⟩
  exact hl.finite H ht.2 hc

theorem Encloses.reaches (h : Encloses r) (hp : Nearby r Q V) : Reaches Q V :=
  fun H => (h hp H).finite hp H

theorem Encloses.permanent (h : Encloses r) (hp : Nearby r Q V) :
    ∃! F : ℝ → Triple3, Permanent Q V F :=
  Reaches.permanent (h.reaches hp) (h.reaches hp.neg) hp.ordinary hp.energy

end Early

end Burrau

end ThreeBody.Space
