module

public import ThreeBody.SpatialFamilyCases

/-! # All visits and the global closest pass for perturbed initial data -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

open Extended

variable {ms : List Report} {ws : Fin ms.length → Surface.Ports}
  {arr τ dep : Fin ms.length → ℝ} {s e : ℝ} {b : Box} {gs : List Panel}

theorem boundary (hse : s ≤ e) (hp : Surface.Profile F s e ms ws arr τ dep) :
    Safe F s ∧ Safe F e := by
  constructor
  · intro q
    by_contra! h
    obtain ⟨i,_,h₀,_⟩ := (hp.inside s (left_mem_Icc.mpr hse) q).mp h
    exact (hp.times i).1.asymm h₀
  intro q
  by_contra! h
  obtain ⟨i,_,_,h₁⟩ := (hp.inside e (right_mem_Icc.mpr hse) q).mp h
  exact (hp.times i).2.2.2.asymm h₁

variable {arr₁ τ₁ dep₁ : Fin 27 → ℝ}

theorem from_profile (hp : Surface.Profile F 0 49 twentySeven clock49 arr₁ τ₁ dep₁) :
    History F 49 ∧ Totals F 49 15 12 := by
  have he := hp.toEnumeration
  have hle := before he (by norm_num : ((24:ℚ):ℝ) ≤ 49) prefix24
  push_cast at hle
  have hbest : ClosestOn F 0 49 .bc (τ₁ (8 : Fin 27)) :=
    closestOn hp.toEpisodes (boundary (by norm_num) hp).1 (boundary (by norm_num) hp).2 ninth49
  exact ⟨history hle hbest,fun t ht => (clear_ab hp t ht).le,
    (pair_count he .ac).trans split49.2.1,(pair_count he .bc).trans split49.2.2⟩

/-- In addition to the error estimates the entire observation history
survives, including the accuracy of the fourteen fixed predictions. -/
structure Stable (b : Box) (M : Masses) (Q V : Triple3) (F : ℝ → Triple3) : Prop
    extends Outcome box49 b M Q V F where
  history : History F 49
  totals : Totals F 49 15 12
  clear : ∀ t ∈ Icc (0:ℝ) 49, 3/5 < distance F .ab t
  early : (Surface.contacts F 0 12).ncard = 14 ∧
    (Surface.contacts F 0 24).ncard = 26
  spent : Durations F

theorem Outcome.profile49 (h : Outcome box49 b M Q V F) :
    ∃ a u d : Fin 27 → ℝ, Surface.Profile F 0 49 twentySeven clock49 a u d := by
  have hv := h.timeline
  change ∃ a u d : Fin 27 → ℝ, Surface.Profile F 0 ((49:ℚ):ℝ) twentySeven clock49 a u d at hv
  push_cast at hv
  exact hv

theorem through49 (hc : checkBox box49 gs = some b)
    (h : Cube (1/2^736) M Q V) : ∃! F, Stable b M Q V F := by
  have h' : Cube (box49.radius:ℝ) M Q V := by
    change Cube (((1:ℚ)/2^736:ℚ):ℝ) M Q V
    push_cast
    exact h
  obtain ⟨f,hf,hu⟩ := uniform hc h'
  obtain ⟨a,u,d,hp⟩ := hf.profile49
  have hv := from_profile hp
  exact ⟨f,⟨hf,hv.1,hv.2,clear_ab hp,earlier_crossings hp,durations hp⟩,
    fun g hg => hu g hg.toOutcome⟩

end Newton.Family

end ThreeBody.Space
