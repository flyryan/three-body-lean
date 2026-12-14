module

public import ThreeBody.SpaceNewtonRibbonScan

/-! # Physical meaning, complete itinerary and prediction guarantees at every multiplier -/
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
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}

variable {ws : List Piece} {T : ℚ} {τ : Fin ts.length → ℝ}

lemma visit_transfer {Y : ℝ → Triple3} (he : F =ᶠ[𝓝 t] Y) (i : Pair) :
    Visit F i t ↔ Visit Y i t := by
  have hh : distance F i =ᶠ[𝓝 t] distance Y i :=
    he.mono fun z hz => by rw [distance,distance,hz]
  exact and_congr (by rw [hh.eq_of_nhds]) hh.isLocalMin_iff

lemma Listing.transfer {Y : ℝ → Triple3} (hh : Listing R Y x s z ts τ)
    (he : ∀ t ∈ Icc s z, F =ᶠ[𝓝 t] Y) :
    Listing R F x s z ts τ := by
  refine ⟨hh.strict,hh.inside,?_,fun t ht i hv =>
    hh.complete t ht i ((visit_transfer (he t ht) i).mp hv)⟩
  intro j
  have hv := he _ (Ioo_subset_Icc_self (hh.inside j))
  have hu := hh.correct j
  refine ⟨(visit_transfer hv _).mpr hu.visit,hu.time,?_⟩
  rw [distance,hv.eq_of_nhds]
  exact hu.dist

lemma start (H : MaximalFlight M Q V D F) (hc : b₁.time C.size x = 0)
    (hq : ‖Q-b₁.point C.size x‖ ≤ (b₁.eq:ℝ)) (hv : ‖V-b₁.rate x‖ ≤ (b₁.ev:ℝ)) :
    At C.size b₁ x (filled M Q V D F) := by
  have he := inside H H.flight.origin
  constructor
  · rwa [hc,←he.eq_of_nhds,H.position]
  rwa [hc,←he.deriv_eq,H.velocity.deriv]

/-- This implication does not require the flight to reach T as a hypothesis.
It includes inputs of zero angular momentum. All coordinates and mass
products may vary over the indicated real uncertainty sets. -/
theorem physical (hl : C.model.Matches M₀) (hn : Tight.Nearby C.model C.perturb M)
    (H : MaximalFlight M Q V D F) (hx : |x| ≤ 1)
    (hq : ‖Q-b₁.point C.size x‖ ≤ (b₁.eq:ℝ)) (hv : ‖V-b₁.rate x‖ ≤ (b₁.ev:ℝ))
    (hs : accepts C b₁ ts T ws = true) :
    Icc (0:ℝ) T ⊆ D ∧
    (∀ t ∈ Icc (0:ℝ) T, Apart (F t) C.away ∧ Sundman.ordinary (F t)) ∧
    ∃ τ, Listing C.size F x 0 T ts τ := by
  have hc : b₁.time C.size x = 0 := by
    have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1)
    have hu := of_decide_eq_true hh.1
    simpa using atClock_ok hu.1 hh.2 hx
  obtain ⟨hp,ht,hw⟩ := accepts_ok hl hn (dynamics H) hx (start H hc hq hv) hs
  have ha := hw.domain ht
  have hd : Icc (0:ℝ) T ⊆ D := fun t hz => inside_of_apart ((ha t hz).ordinary hp)
  obtain ⟨τ,hτ⟩ := hw.enumeration ht
  refine ⟨hd,fun t hz => ?_,τ,hτ.transfer (fun _ hz => inside H (hd hz))⟩
  rw [(inside H (hd hz)).eq_of_nhds]
  exact ⟨ha t hz,(ha t hz).ordinary hp⟩

end Ribbon

end Newton

end ThreeBody.Space
