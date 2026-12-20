module

public import LineOpen.Neighborhood
public import LineOpen.Sampling

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}

/-- Every neighborhood of any positive four mass values contains a
rational mass vector together with an open neighborhood on which the
fixed-plane conclusion holds. This includes neighborhoods of exceptional
masses. There is no numerical modulus in this statement. -/
theorem nearby (m : Vec ℝ) (h : ∀ i,0<m i) {U : Set (Vec ℝ)} (u : U∈𝓝 m) :
    ∃ (q : Vec ℚ) (V : Set (Vec ℝ)), IsOpen V ∧ (fun i=>(q i:ℝ))∈V ∧ V⊆U ∧
      ∀ n∈V, (∀ i,0<n i) ∧ Restriction n := by
  obtain ⟨P,hp,ok⟩:=restriction
  obtain ⟨B,hb,op,v⟩:=mem_nhds_iff.mp u
  let A := {r : Vec ℝ | ∀ i,0<r i}
  have o := (op.inter pos_open).inter (region_open P)
  have e : (B ∩ A ∩ region P).Nonempty :=
    near hp (h 0).ne' (op.inter pos_open) ⟨v,h⟩
  obtain ⟨q,b⟩:=rationals.exists_mem_open o e
  exact ⟨q,B ∩ A ∩ region P,o,b,fun _ j=>hb j.1.1,fun _ j=>⟨j.1.2,ok _ j.2.2⟩⟩

/-- A relative open dense portion of the positive orthant and a
distribution-free finite grid bound from the very same equation. -/
theorem common :
    ∃ P : Equation, P≠0 ∧ IsOpen (region P) ∧
      (∀ m, (∀ i,0<m i) → m∈closure (region P)) ∧
      (∀ m∈region P, Restriction m) ∧
      (∀ S : Finset ℝ, (∀ a∈S,0<a) →
        (missed P S).card ≤ degree P*S.card^3) := by
  obtain ⟨P,hp,ok⟩:=restriction
  refine ⟨P,hp,region_open P,?_,fun m h=>ok m h.2,?_⟩
  · intro m p
    rw [mem_closure_iff]
    intro U op hm
    exact near hp (p 0).ne' op hm
  · intro S hs
    exact grid_count hp S hs

end LineOpen
