module

public import ThreeBody.SpaceNewtonSecBatch
public import ThreeBody.SpaceNewtonDecodeSlot

/-! # Coupled readout on physical maximal flights with fixed common offsets. -/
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

variable {η T : ℚ} {ws : List Piece} {w₀ : Piece}
  {s₀ s₁ : State} {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
  {τ σ τ' σ' : Fin ts.length → ℝ}

variable {Q' V' : Triple3} {D' : Set ℝ}

/-- The displacement from the prescribed launch is the same in both experiments.
The actual mass model is also fixed when comparing them. -/
structure Shared (R : ℕ) (b : Anchor) (x y : ℝ) (Q V Q' V' : Triple3) : Prop where
  place : ‖Q-b.point R x‖ ≤ (b.eq:ℝ)
  speed : ‖V-b.rate x‖ ≤ (b.ev:ℝ)
  commonQ : Q-b.point R x = Q'-b.point R y
  commonV : V-b.rate x = V'-b.rate y

lemma Shared.rightQ (h : Shared R b₁ x y Q V Q' V') :
    ‖Q'-b₁.point R y‖ ≤ (b₁.eq:ℝ) := h.commonQ ▸ h.place

lemma Shared.rightV (h : Shared R b₁ x y Q V Q' V') :
    ‖V'-b₁.rate y‖ ≤ (b₁.ev:ℝ) := h.commonV ▸ h.speed

lemma Shared.aligned_start (h : Shared C.size b₁ x y Q V Q' V')
    (H : MaximalFlight M Q V D F) (J : MaximalFlight M Q' V' D' G)
    (h₁ : b₁.time C.size x = 0) (h₂ : b₁.time C.size y = 0) :
    Together C.size 0 b₁ x y (filled M Q V D F) (filled M Q' V' D' G) := by
  have hf := inside H H.flight.origin
  have hg := inside J J.flight.origin
  refine aligned (start H h₁ h.place h.speed) (start J h₂ h.rightQ h.rightV) ?_ ?_
  · rw [offset,offset,h₁,h₂,←hf.eq_of_nhds,←hg.eq_of_nhds,H.position,J.position,h.commonQ]
  rw [drift,drift,h₁,h₂,←hf.deriv_eq,←hg.deriv_eq,H.velocity.deriv,J.velocity.deriv,h.commonV]

lemma Duo.transfer {F' G' : ℝ → Triple3} (h : Duo R p₀ η F' G' x y t s)
    (hf : F t = F' t) (hg : G s = G' s) : Duo R p₀ η F G x y t s := by
  refine ⟨h.time,?_⟩
  rw [distance,distance,hf,hg]
  exact h.dist

lemma listing_same (H : MaximalFlight M Q V D F) (J : MaximalFlight M Q V D' G)
    (hd : Icc (0:ℝ) T ⊆ D) (ht : Listing R F x 0 T ts τ) (hs : Listing R G x 0 T ts σ) :
    ∀ j, Duo R (ts.get j) η F G x x (τ j) (σ j) := by
  have hu := (H.unique J).2
  have hw : Listing R F x 0 T ts σ :=
    hs.transfer fun _ ha => Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨D,H.flight.isOpen.mem_nhds (hd ha),fun _ hz => hu hz⟩
  have he : Ordered R F x 0 T ts τ := ⟨ht.strict,ht.inside,ht.correct⟩
  obtain rfl := he.same hw
  intro j
  constructor
  · simp
  simp only [distance,hu (hd (Ioo_subset_Icc_self (ht.inside j))),sub_self,abs_zero,mul_zero,le_refl]

include hl hn hx hy in
theorem flights (H : MaximalFlight M Q V D F) (J : MaximalFlight M Q' V' D' G)
    (h : Shared C.size b₁ x y Q V Q' V')
    (ha : accepts C b₁ ts T ws = true) (he : extra C η 0 b₁ ts ws = true)
    (ht : Listing C.size F x 0 T ts τ) (hs : Listing C.size G y 0 T ts σ) :
    ∀ j, Duo C.size (ts.get j) η F G x y (τ j) (σ j) := by
  have hd := (physical hl hn H hx h.place h.speed ha).1
  by_cases heq : x = y
  · subst y
    have hq := sub_left_injective h.commonQ
    have hv := sub_left_injective h.commonV
    subst Q' V'
    exact listing_same H J hd ht hs
  have hd' := (physical hl hn J hy h.rightQ h.rightV ha).1
  have hh := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1
  have hr := (of_decide_eq_true hh.1).1
  have h₀ := h.aligned_start H J (by simpa using atClock_ok hr hh.2 hx)
    (by simpa using atClock_ok hr hh.2 hy)
  obtain ⟨_,_,τ',σ',ht',hs',hw⟩ := accepted hl hn (dynamics H) (dynamics J) hx hy heq h₀ ha he
  have he₁ := ht'.same (ht.transfer (fun _ hu => (inside H (hd hu)).symm))
  have he₂ := hs'.same (hs.transfer (fun _ hu => (inside J (hd' hu)).symm))
  subst τ' σ'
  intro j
  exact (hw j).transfer (inside H (hd (Ioo_subset_Icc_self (ht.inside j)))).eq_of_nhds
    (inside J (hd' (Ioo_subset_Icc_self (hs.inside j)))).eq_of_nhds

end Ribbon.Sec

end Newton

end ThreeBody.Space
