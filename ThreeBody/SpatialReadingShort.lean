module

public import ThreeBody.SpatialReadingCount

/-! # The seven and eight observations in the clock at a binary contact -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
variable {q : ℝ → ℝ} {α β γ δ ε : ℝ} {A₁ A₂ : Imprint} {r₁ r₂ v₁ v₂ : ℝ}

lemma packet_iff_eq (hp : Inclination A₁ r₁ v₁ p s) (hq : Inclination A₂ r₂ v₂ q t) :
    Matches p s q t ↔ A₁=A₂ := by
  constructor
  · rintro ⟨X,hx,hy⟩
    exact (Imprint.unique hp.eight.seven hx).trans (Imprint.unique hy hq.eight.seven)
  rintro rfl
  exact ⟨_,hp.eight.seven,hq.eight.seven⟩

lemma same_extra (hp : Inclination A₁ r₁ v₁ p s) (hq : Inclination A₂ r₂ v₂ q t) :
    Eight p s q t ↔ A₁=A₂ ∧ r₁=r₂ := by
  constructor
  · rintro ⟨X,r,hx,hy⟩
    obtain ⟨h₁,h₂⟩ := Fork.extra_unique hp.eight hx
    obtain ⟨h₃,h₄⟩ := Fork.extra_unique hy hq.eight
    exact ⟨h₁.trans h₃,h₂.trans h₄⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨_,_,hp.eight,hq.eight⟩

theorem shorter (j : RecordAt p s) (k : RecordAt q t)
    (hp : Inclination A₁ r₁ v₁ p s) (hq : Inclination A₂ r₂ v₂ q t)
    (ha : 0 < A₁.residue) :
    (Jet 10 p s q t ↔ Matches p s q t) ∧
    (Jet 11 p s q t ↔ Matches p s q t) ∧
    (Jet 12 p s q t ↔ Eight p s q t) := by
  have hh := fun {m : ℕ} (hl : 4≤m) (hr : m≤13) => prefix_iff hl hr j k hp hq ha
  rw [hh (m:=10) (by decide) (by decide),hh (m:=11) (by decide) (by decide),
    hh (m:=12) (by decide) (by decide),packet_iff_eq hp hq,same_extra hp hq]
  exact ⟨Prefix.ten (by decide) (by decide),Prefix.ten (by decide) (by decide),Prefix.twelve⟩

theorem Site.observations (j : Site M e D f s) :
    ∃ A b v, Inclination A b v (inertiaAt M f) s ∧ 0 < A.residue := by
  obtain ⟨d,h⟩ := j.sight
  obtain ⟨A,b,v,hh⟩ := h.inclination
  exact ⟨A,b,v,hh,(h.seven_limits.unique hh.2.2).1 ▸ sig_pos M⟩

theorem observations (H : MaximalFlight M P V D f) (ht : t∈D)
    (hc : ¬Sundman.ordinary (f t)) :
    ∃ A b v, Inclination A b v (inertiaAt M f) t ∧ 0 < A.residue := by
  rcases (labels_split f t).mp hc with h|h|h
  · exact (Site.mk H.flight ht h).observations
  · simpa only [Inertia.cycle_trace] using
      (Site.mk (cycle_maximal H).flight ht h).observations
  simpa only [Inertia.cycle_trace] using
    (Site.mk (cycle_maximal (cycle_maximal H)).flight ht h).observations

end ThreeBody.Space.Tidal.LongRange.Impact
