module

public import ThreeBody.SpaceRarityBudget

/-! # Optimality against physical mass systems at any gravity -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Polynomial Turning Locator

/-- Fixed units for the two lighter bodies. -/
structure Input (G : ℝ) (q : ℚ) (M : Masses) : Prop where
  gravity : M.G=G
  first : M.m₁=100*(q:ℝ)
  second : M.m₂=41
  third : M.m₃=59
  heavy : 59≤M.m₁

variable {G d a b c : ℝ} {q : ℚ} {M : Masses}

lemma input_exists (hg : 0<G) (hq : 59/100≤(q:ℝ)) :
    ∃ M : Masses, Input G q M := by
  exact ⟨⟨100*q,41,59,G,by linarith,by norm_num,by norm_num,hg⟩,
    rfl,rfl,rfl,rfl,by dsimp;linarith⟩

lemma Input.bounds (i : Input G q M) : 59/100≤(q:ℝ) := by
  linarith only [i.first,i.heavy]

lemma Input.shape (i : Input G q M) :
    curvature (heaviest M)=K ∧ ratio (heaviest M)=q := by
  have hu : heaviest M=M := by
    rw [heaviest,ite_eq_left ⟨by linarith [i.second,i.heavy],by linarith [i.third,i.heavy]⟩]
  rw [hu]
  refine ⟨shares (by rw [i.second,i.third]; norm_num),?_⟩
  rw [ratio,i.first,i.second,i.third]
  ring

theorem Input.correct (i : Input G q M) : price M (quick q) :=
  quick_ok i.shape.1 i.shape.2

lemma Input.exact (h : Diagram d a b c) (i : Input G q M) :
    price M 18 ↔ d<(q:ℝ) := (h.rational i.shape.1 i.shape.2).2

/-- On any two actual mass systems in this family, agreement on the
tests must imply agreement on the least sufficient order. -/
def Decides (G : ℝ) (s : Finset ℚ[X]) : Prop :=
  ∀ {u v : ℚ} {M N : Masses}, Input G u M → Input G v N →
    (∀ p∈s, signAt p u=signAt p v) → ∀ n, price M n ↔ price N n

theorem criterion (hg : 0<G) (h : Diagram d a b c) (s : Finset ℚ[X]) :
    Decides G s ↔ Distinguishes d s := by
  constructor
  · intro he u v hu hl hh
    obtain ⟨M,hM⟩ := input_exists hg hu
    obtain ⟨N,hN⟩ := input_exists hg (hu.trans (hl.trans hh).le)
    by_contra! hn
    exact hl.not_gt ((Input.exact h hM).mp ((he hM hN hn 18).mpr
      ((Input.exact h hN).mpr hh)))
  intro he u v M N hM hN hv n
  have hi : quick u=quick v := by
    have eq : d<(u:ℝ) ↔ d<(v:ℝ) := by
      constructor
      · intro ha
        by_contra hb
        obtain ⟨p,hp,hn⟩ := he v u hN.bounds
          ((le_of_not_gt hb).lt_of_ne (h.irrational v).1.symm) ha
        exact hn (hv p hp).symm
      intro hb
      by_contra ha
      obtain ⟨p,hp,hn⟩ := he u v hM.bounds
        ((le_of_not_gt ha).lt_of_ne (h.irrational u).1.symm) hb
      exact hn (hv p hp)
    have h₀ := ((test h u).trans eq).trans (test h v).symm
    unfold quick at h₀ ⊢
    split_ifs at h₀ ⊢ <;> omega
  have hn : price N (quick u) := by rw [hi]; exact hN.correct
  exact ⟨fun h₁ => (unique_order h₁ hM.correct).symm ▸ hn,
    fun h₁ => (unique_order h₁ hn).symm ▸ hM.correct⟩

/-- Sharp simultaneous complexity on the physical family, for any prescribed
positive gravitational constant. Both rational masses and rational test
coefficients are essential to the formulation. -/
theorem optimal (hg : 0<G) (count degree : ℕ) :
    (∃ s : Finset ℚ[X], Decides G s ∧ s.card≤count ∧
      ∀ p∈s, p.natDegree≤degree) ↔ 2≤count ∧ 29≤degree := by
  obtain ⟨d,a,b,c,h⟩ := diagram
  simp_rw [criterion hg h]
  exact budget h _ _

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
