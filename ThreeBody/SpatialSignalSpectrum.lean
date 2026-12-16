module

public import ThreeBody.SpatialSignalRelabel

/-! # The complete set of mass triples for a recurrent escaping pair -/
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

/-- An ordered mass list at the allowed scale. Cycling chooses the outside
body, and the last pair is unordered. -/
def Allowed (M N : Masses) (r : ℝ) := ∃ K, Listed N K ∧ ScaleMatch M K r

def TailFits (M : Masses) (p : ℝ → ℝ) :=
  ∃ Q W F g, MaximalFlight M Q W F g ∧ (∀ᶠ t in atTop, t ∈ F) ∧
    p =ᶠ[atTop] inertiaAt M g

lemma eventually_in (ho : Outcome D f) : ∀ᶠ t in atTop, t ∈ D := by
  obtain ⟨T,_,_,ht,_⟩ := ho.1
  exact Filter.eventually_of_mem (Ici_mem_atTop T) (fun _ hi => ht hi)

theorem permitted (H : MaximalFlight M P V D f) (ho : Outcome D f) (hc : Contacts f)
    (hr : compatible M.G N.G r) (h : TailFits N (inertiaAt M f)) : Allowed M N r := by
  obtain ⟨Q,W,F,g,K,ht,hp⟩ := h
  obtain ⟨_,_,L,_,hl,hm,_⟩ := (Often.record H ho hc ht hp).weigh H K ho hr
  exact ⟨L,hl,hm⟩

theorem attained (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P)
    (hr : compatible M.G N.G r) (h : Allowed M N r) :
    Realizable N D (inertiaAt M f) := by
  obtain ⟨L,hl,hm⟩ := h
  rw [←listed_gravity hl] at hr
  exact ((realize H hp).scaled hr hm).listed hl

lemma tail (ho : Outcome D f) (h : Realizable N D p) : TailFits N p := by
  obtain ⟨Q,W,g,K,_,he⟩ := h
  exact ⟨Q,W,D,g,K,eventually_in ho,(eventually_in ho).mono (fun _ ht => he ht)⟩

/-- Exactly which ordered masses at any prescribed gravity reproduce a late
record? Every compatible list reproduces even the entire graph and lifetime. -/
theorem spectrum (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P)
    (ho : Outcome D f) (hc : Contacts f) (hr : compatible M.G N.G r) :
    (TailFits N (inertiaAt M f) ↔ Allowed M N r) ∧
    (Realizable N D (inertiaAt M f) ↔ Allowed M N r) := by
  have hi := permitted H ho hc hr
  have he := attained H hp hr
  exact ⟨⟨hi,fun h => tail ho (he h)⟩,⟨fun h => hi (tail ho h),he⟩⟩

theorem prescribed (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P)
    (ho : Outcome D f) (hc : Contacts f) (hg : M.G=N.G) :
    Realizable N D (inertiaAt M f) ↔ ∃ L, Listed N L ∧ Echo.SamePair M L := by
  have hr : compatible M.G N.G 1 := ⟨zero_lt_one,by rw [hg,one_pow,mul_one]⟩
  simp only [(spectrum H hp ho hc hr).2,Allowed,same_scale]

end ThreeBody.Space.Tidal.LongRange.Impact
