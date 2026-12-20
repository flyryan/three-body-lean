module

public import MassPath.Steps

@[expose] public section
noncomputable section
namespace MassPath
open LineOpen Four LineGuard Set Filter Topology
open scoped Matrix Classical

/-- A single direction, chosen before the initial masses and before
the scale of the increments. Each ray has at most D exclusions from
the same open set. In particular there is always an admissible point
in D + 1 consecutive steps starting at any mass list. -/
theorem direction :
    ∃ (D : ℕ) (v : Fin 4→ℕ) (V : Set (Vec ℝ)),
      v 0=1 ∧ (∀ i,0<v i ∧ v i≤D+1) ∧ IsOpen V ∧
      (∀ m∈V, (∀ i,0<m i) ∧ Restriction m) ∧
      ∀ m : Vec ℝ, (∀ i,0<m i) →
        (∃ F : Finset ℝ, F.card≤D ∧ ∀ t,0≤t → t∉F → change m (slope v) t∈V) ∧
        (∀ h : ℝ,0<h → ∃ k : ℕ,k≤D ∧ change m (slope v) (k*h)∈V) ∧
        (∀ᶠ t in 𝓝[>] (0:ℝ),change m (slope v) t∈V) ∧
        (∀ᶠ t in atTop,change m (slope v) t∈V) := by
  obtain ⟨P,p,ok⟩:=restriction
  obtain ⟨v,z,k,r⟩:=small p
  refine ⟨degree P,v,zone P,z,k,open_zone P,fun m g=>⟨g.1,ok m g.2.2⟩,?_⟩
  intro m a
  let F:=exceptions P m (slope v)
  have c : F.card≤degree P:=count P m (slope v)
  have t : ∀ s,0≤s → s∉F → change m (slope v) s∈zone P :=
    fun s i j=>regular a r i j
  refine ⟨⟨F,c,t⟩,?_,?_,?_⟩
  · intro h e
    obtain ⟨j,mx,y⟩:=available _ F c e
    exact ⟨j,mx,t _ (mul_nonneg (Nat.cast_nonneg _) e.le) y⟩
  · filter_upwards [punctured F,self_mem_nhdsWithin] with u i j
    exact t u (show 0<u from j).le i
  · filter_upwards [at_end F,eventually_ge_atTop 0] with u i j
    exact t u j i

end MassPath
