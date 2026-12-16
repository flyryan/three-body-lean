module

public import ThreeBody.SpaceRarityMixed

/-! # Every finite family of rational polynomial tests has to reach degree twenty-nine -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Set Polynomial Filter
open scoped Topology
variable {d a b c x : ℝ}

def tone (x : ℝ) : ℤ := if 0<x then 1 else if x<0 then -1 else 0

def signAt (p : ℚ[X]) (x : ℝ) : ℤ := tone (aeval x p)

/-- Read any number of polynomial signs with rational coefficients, with
arbitrary postprocessing. The domain includes every rational heavy mass
starting at 59, i.e. any q ≥ 59/100. -/
def Distinguishes (d : ℝ) (s : Finset ℚ[X]) : Prop :=
  ∀ u v : ℚ, 59/100≤(u:ℝ) → (u:ℝ)<d → d<(v:ℝ) →
    ∃ p∈s, signAt p u≠signAt p v

theorem near (h : Diagram d a b c) {P : ℝ → Prop} (event : ∀ᶠ z in 𝓝 d, P z) :
    ∃ u v : ℚ, 59/100≤(u:ℝ) ∧ (u:ℝ)<d ∧ d<(v:ℝ) ∧ P u ∧ P v := by
  obtain ⟨δ,hδ,hp⟩ := Metric.eventually_nhds_iff.mp event
  obtain ⟨u,hu,h₁⟩ := exists_rat_btwn (show max (59/100) (d-δ)<d from
    max_lt (by linarith [h.order.1]) (by linarith))
  obtain ⟨v,h₂,hv⟩ := exists_rat_btwn (show d<d+δ by linarith)
  rw [max_lt_iff] at hu
  exact ⟨u,v,hu.1.le,h₁,h₂,
    hp (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith only [h₁,hδ,hu.2]),
    hp (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith only [h₂,hδ,hv])⟩

lemma unchanged {p : ℚ[X]} (h : aeval x p ≠ 0) :
    ∀ᶠ z in 𝓝 x, signAt p z=signAt p x ∧ aeval z p≠0 := by
  have hc : Continuous (fun y : ℝ => aeval y p) := p.continuous_aeval
  rcases lt_or_gt_of_ne h with ha|ha
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ha)] with y hy
    change aeval y p<0 at hy
    exact ⟨by simp [signAt,tone,ha,hy,ha.not_gt,hy.not_gt],hy.ne⟩
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ha)] with y hy
  change 0<aeval y p at hy
  exact ⟨by simp [signAt,tone,ha,hy],hy.ne'⟩

theorem needs_root (h : Diagram d a b c) {s : Finset ℚ[X]} (law : Distinguishes d s) :
    ∃ p ∈ s, p≠0 ∧ aeval d p=0 := by
  by_contra! hn
  have hev : ∀ᶠ x in 𝓝 d, ∀ p ∈ s, signAt p x=signAt p d := by
    apply (Finset.eventually_all _).mpr
    intro p hp
    by_cases hz : p=0
    · simp [hz,signAt]
    exact (unchanged (hn p hp hz)).mono (fun _ hu => hu.1)
  obtain ⟨u,v,hu,h₁,h₂,h₃,h₄⟩ := near h hev
  obtain ⟨p,hp,ha⟩ := law u v hu h₁ h₂
  exact ha ((h₃ p hp).trans (h₄ p hp).symm)

theorem needs_degree (h : Diagram d a b c) {s : Finset ℚ[X]} (law : Distinguishes d s) :
    ∃ p ∈ s, 29≤p.natDegree := by
  obtain ⟨p,hp,h₀,hz⟩ := needs_root h law
  have hn := natDegree_le_of_dvd (minpoly.dvd ℚ d hz) h₀
  exact ⟨p,hp,by rwa [h.degree.2] at hn⟩

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
