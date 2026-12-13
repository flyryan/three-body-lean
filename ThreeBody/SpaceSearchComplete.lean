module

public import ThreeBody.SpaceSearchLimit

/-! # Attainable physical times have a purely rational witness -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}

variable {l r : ℚ} {N : ℕ} {u : ℝ}

/-- For an exact certificate at fixed bracket and order, arbitrary changes
of the rational approximations within their precision contracts are allowed. -/
theorem eventually_accept (H : Accurate o a T) (C : Certificate a T (ε:ℝ) l r N) :
    ∀ᶠ k in atTop, check o ε ⟨l,r,N,k⟩ = true := by
  have h₁ := H.residual_limit (l := l) (r := r) (N := N)
    ((edge_left _ _).trans C.inside.le)
  have h₂ := H.residual_limit (l := l) (r := r) (N := N)
    ((edge_right _ _).trans C.inside.le)
  have h₃ := H.margin_limit l r N
  have h₄ := radius_limit l r N
  have h₅ := H.high_limit C.inside N
  have h₆ := (h₄.const_mul 32).add ((noise_limit.const_mul 8).mul h₅)
  rw [mul_zero,zero_mul,add_zero] at h₆
  filter_upwards [(h₁.add h₃).eventually_lt_const C.before,
    h₃.eventually_lt h₂ C.after, h₄.eventually_lt_const C.small,
    (h₄.const_mul 2).eventually_lt h₅ C.height,
    h₆.eventually_lt ((h₅.pow 3).const_mul (ε:ℝ)) C.precise]
    with k hbefore hafter hsmall hheight hprecise
  exact (check_real _ _ _).mpr ⟨C.order,C.inside,hbefore,hafter,hsmall,hheight,hprecise⟩

theorem complete (H : Accurate o a T) (D : DiskData v a)
    (hu : |u| < 1) (ht : stamp (v u) = T) (hε : 0 < ε) :
    ∃ b : Box, check o ε b = true := by
  obtain ⟨l,r,N,C⟩ := D.complete hu ht (Rat.cast_pos.mpr hε)
  obtain ⟨k,hk⟩ := (eventually_accept H C).exists
  exact ⟨⟨l,r,N,k⟩,hk⟩

theorem range_iff (H : Accurate o a T) (D : DiskData v a) (hε : 0 < ε) :
    (∃ b : Box, check o ε b = true) ↔ ∃ u : ℝ, |u| < 1 ∧ stamp (v u) = T := by
  constructor
  · rintro ⟨b,hb⟩
    exact attains hb (H.onBox b) D
  rintro ⟨u,hu,ht⟩
  exact complete H D hu ht hε

theorem unique_parameter (ok : check o ε b = true) (H : AccurateAt o a T b)
    (D : DiskData v a) : ∃! u : ℝ, |u| < 1 ∧ stamp (v u) = T := by
  obtain ⟨w,hw,he⟩ := attains ok H D
  exact ⟨w,⟨hw,he⟩,fun _ hz => D.clock.injOn (abs_lt.mp hz.1)
    (abs_lt.mp hw) (hz.2.trans he.symm)⟩

end Search

end ThreeBody.Space
