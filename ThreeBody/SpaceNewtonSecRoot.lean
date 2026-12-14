module

public import ThreeBody.SpaceNewtonSecRay

/-! # Pairing the physical zeros and bounding their panel-time displacement. -/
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

variable {η : ℚ}
variable (hd : x ≠ y) (hz : Zoom C m g r₁ p₀ η)
  (hsync : p₀.sync b₁ g)
  (hh : (monitor C g r₁ p₀.label).Hit p₀ (g.short C.size) (g.long C.size))


def call (R : ℕ) (b : Anchor) (g : Sheet) (x t : ℝ) : ℝ :=
  b.time R x + timeValue R g.span x * t

structure Root (R : ℕ) (b : Anchor) (g : Sheet) (p : Target)
    (x : ℝ) (F : ℝ → Triple3) (t : ℝ) : Prop where
  interior : t ∈ Ioo (0:ℝ) 1
  zero : spin R b g p.label x F t = 0
  near : |t-1/2| ≤ width R g p
  meet : p.Meets R F x (call R b g x t)

lemma Root.inside (h : Root R b₁ g p₀ x F t) (hp : 0 < timeValue R g.span x) (a b : ℚ) :
    call R b₁ g x t ∈ Ioo (b₁.time R x) ((b₁.after g a b).time R x) := by
  rw [time_advance]
  exact ⟨lt_add_of_pos_right _ (mul_pos hp h.interior.1),
    add_lt_add_right (mul_lt_of_lt_one_right hp h.interior.2) _⟩

include hg hl hn HF hx hsync hh in
lemma find_root (hb₀ : At C.size b₁ x F) :
    ∃ t, Root C.size b₁ g p₀ x F t := by
  have hr := hg.resolved hl hn HF hx hb₀ p₀.label
  have hw := hg.fence.clock hx
  have h₀ := hg.fence.positive
  obtain ⟨t,ht,he,_⟩ := hr.locate hh h₀ hw.1 hw.2 (Target.synced (p:=p₀) (g:=g) (b₁:=b₁) hsync C.size hx)
  obtain ⟨s,hs,hz,hb'⟩ := hr.bracket hh hw.1 hw.2
  have ht' := Ioo_subset_Icc_self ht
  have he' := hr.1.law.zero ht' ((shift_min hr.1.forward.ne').mpr he.visit.2)
  have hh' := (hr.rising hh.1).injOn ht' (Ioo_subset_Icc_self hs) (he'.trans hz.symm)
  subst s
  refine ⟨t,ht,hz,?_,he⟩
  rw [width,Rat.cast_div]
  exact hb'.le.trans (div_le_div₀ (by exact_mod_cast hh.2.1.le) le_rfl h₀ hw.1)

include hg hc hl hn HF HG hx hy hb hd hz hh in
lemma root_change (ht : Root C.size b₁ g p₀ x F t) (hs : Root C.size b₁ g p₀ y G s) :
    |t-s| ≤ (lag C m g r₁ p₀:ℝ)*|x-y| := by
  have hr := hg.resolved hl hn HF hx hb.head p₀.label
  have h₀ : 0 < ((monitor C g r₁ p₀.label).slope:ℝ) := by exact_mod_cast hh.1.2
  have hu := Ioo_subset_Icc_self hs.interior
  have hp := root_shift hr.1.law (fun _ ha => hr.lower hh.1 ha)
    (Ioo_subset_Icc_self ht.interior) hu ht.zero
  have hv := ray_change hg hc hl hn HF HG hx hy hb hd hz hu hs.near
  rw [hs.zero,sub_zero] at hv
  rw [lag,Rat.cast_div,div_mul_eq_mul_div,le_div_iff₀ h₀,mul_comm]
  exact hp.trans hv

end Ribbon.Sec

end Newton

end ThreeBody.Space
