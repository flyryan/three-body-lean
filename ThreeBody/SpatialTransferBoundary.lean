module

public import ThreeBody.SpatialTransferBits

/-! # An order-eighteen split that no finite binary prefix can distinguish -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Transfer
open Rarity.Arc
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}

variable {W : ℝ}

/-- At and above the critical ratio there is an order-18 split such that every
finite prefix of its true binary expansion also occurs at a rational order-16 split. -/
theorem boundary (h : Best k) (hq : onset k≤q) (hg : 0<G) (hw : 0<W) :
    ∃ s M, Room s ∧ Weights G q W s M ∧ heaviest M=M ∧ ratio M=q ∧ price M 18 ∧
      ∀ N : ℕ, ∀ e : ℝ, 0<e →
        ∃ (z : ℚ) (P : Masses), s<z ∧ (z:ℝ)<s+e ∧ Room z ∧
          Weights G q W z P ∧ heaviest P=P ∧ ratio P=q ∧ price P 16 ∧
          ∀ i<N, digits z i=digits s i := by
  have hq' : 1≤q := by linarith only [h.bounds.1,hq]
  obtain ⟨s,hs,he,ht⟩ := last h hq
  obtain ⟨M,hm,h₁,h₂,_,hu⟩ := model hg hq' hw hs
  refine ⟨s,M,hs,hm,h₁,h₂,hu.mpr he.le,?_⟩
  intro N e hp
  obtain ⟨z,hz,hv,hr,hf⟩ := rational_digits hs N hp
  obtain ⟨P,hp',h₃,h₄,hy,_⟩ := model hg hq' hw hr
  exact ⟨z,P,hz,hv,hr,hp',h₃,h₄,hy.mpr (ht z hz hr.2),hf⟩

/-- A rule may ask for a different finite number of digits at every split.
It sees only the truncations of the smaller share. Only valid inputs matter. -/
def FiniteRule (G q W : ℝ) : Prop :=
  ∃ d : (ℕ → ℕ) → ℕ, ∀ s M, Room s → Weights G q W s M → heaviest M=M → ratio M=q →
    price M (d (digits s)) ∧
      ∃ N, ∀ t, Room t → (∀ i<N, digits t i=digits s i) → d (digits t)=d (digits s)

theorem finite_iff (h : Best k) (hg : 0<G) (hw : 0<W) :
    FiniteRule G q W ↔ q<onset k := by
  constructor
  · rintro ⟨d,hd⟩
    by_contra! hq
    obtain ⟨s,M,hs,hm,h₁,h₂,h₃,hf⟩ := boundary h hq hg hw
    obtain ⟨ha,N,hb⟩ := hd s M hs hm h₁ h₂
    obtain ⟨z,P,_,_,ht,hp,h₄,h₅,h₆,he⟩ := hf N 1 one_pos
    have hc := (hd z P ht hp h₄ h₅).1
    rw [hb z ht he] at hc
    have hu := unique_order ha h₃
    have hv := unique_order hc h₆
    omega
  intro hq
  refine ⟨fun _ => 16,?_⟩
  intro s M _ _ hh hr
  exact ⟨h.below (by rwa [hh,hr]),0,fun _ _ _ => rfl⟩

end Transfer
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
