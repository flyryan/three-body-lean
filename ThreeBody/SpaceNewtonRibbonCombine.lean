module

public import ThreeBody.SpaceNewtonRibbonLedger

/-! # Certify the alternative between zero visits and a single predicted visit -/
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
variable {p₀ : Target} {ts : List Target}

variable (hg : Paid C b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (H : Dynamics M F)
  (hx : |x| ≤ 1) (hb : At C.size b₁ x F)
include hg hl hn H hx hb

theorem Paid.skip (hs : Sweep C F x ((b₁.after g r₁.dq r₁.dv).time C.size x) z ts)
    (hh : quiet C g r₁ = true) : Sweep C F x (b₁.time C.size x) z ts := by
  have hp := hg.fence.span_pos hx
  refine hs.skip (by rw [time_advance]; exact lt_add_of_pos_right _ hp)
    (fun _ ht => hg.full hl hn H hx hb ht) ?_
  intro t ht i
  rw [time_advance] at ht
  obtain ⟨u,hu,rfl⟩ := affine_inside hp ht
  exact (hg.resolved hl hn H hx hb i).missed
    (of_decide_eq_true (allPairs_ok hh i)) hu

theorem Paid.hit (hs : Sweep C F x ((b₁.after g r₁.dq r₁.dv).time C.size x) z ts)
    (hh : confirmed C b₁ g r₁ p₀ = true) :
    Sweep C F x (b₁.time C.size x) z (p₀::ts) := by
  have hp := hg.fence.span_pos hx
  have hh' := Bool.and_eq_true_iff.mp hh
  obtain ⟨hclock,hgood⟩ := of_decide_eq_true hh'.1
  have hw := hg.fence.clock hx
  obtain ⟨u,hu,hm,huniq⟩ := (hg.resolved hl hn H hx hb p₀.label).locate
    hgood hg.fence.positive hw.1 hw.2 (Target.synced (p:=p₀) (g:=g) (b₁:=b₁) hclock _ hx)
  refine hs.hit (fun _ ht => hg.full hl hn H hx hb ht) ?_ hm ?_
  · rw [time_advance]
    exact ⟨lt_add_of_pos_right _ (mul_pos hp hu.1),
      add_lt_add_right (mul_lt_of_lt_one_right hp hu.2) _⟩
  intro t ht i hv
  rw [time_advance] at ht
  obtain ⟨a,ha,rfl⟩ := affine_inside hp ht
  rcases of_decide_eq_true (allPairs_ok hh'.2 i) with rfl|hn'
  · exact ⟨rfl,by rw [huniq _ ha hv]⟩
  exact ((hg.resolved hl hn H hx hb i).missed hn' ha hv).elim

end Ribbon

end Newton

end ThreeBody.Space
