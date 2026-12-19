module

public import Axis.Transfer

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [CharZero F] {D : Derivation ℤ F F}

variable {S : Finset ι} {x d w : ι → F} {i j : ι}

open scoped Classical
theorem transversal {κ : Type} [DecidableEq κ] (f : ι→κ) (s : Finset ι) (p : i∈s) :
    ∃ T⊆s, i∈T ∧ Set.InjOn f T ∧ T.image f=s.image f := by
  obtain ⟨t,q,r⟩ := exists_max_image (s.powerset.filter (fun t : Finset ι => i∈t ∧ Set.InjOn f t))
    card (by
      refine ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr p),
        mem_singleton_self i,?_⟩⟩
      simp)
  obtain ⟨b,h,g⟩ := mem_filter.mp q
  have e := mem_powerset.mp b
  refine ⟨t,e,h,g,Subset.antisymm (image_subset_image e) ?_⟩
  intro y hy
  obtain ⟨j,a,rfl⟩ := mem_image.mp hy
  by_contra bad
  have n : j∉t := fun u => bad (mem_image_of_mem _ u)
  have m (l : ι) (hl : l∈t) (eq : f l=f j) : False := bad (mem_image.mpr ⟨l,hl,eq⟩)
  have k : Set.InjOn f ↑(insert j t) := by
    intro u hu v hv w
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
    · rfl
    · exact (m _ hv' w.symm).elim
    · exact (m _ hu' w).elim
    · exact g hu' hv' w
  have m := r (insert j t) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset a e),
    mem_insert_of_mem h,k⟩)
  rw [card_insert_of_notMem n] at m
  omega

omit [CharZero F] in
theorem RankTwo.mono {T : Finset ι} (k : RankTwo D S x) (e : T⊆S) : RankTwo D T x :=
  fun i p j q n l f => k i (e p) j (e q) n l (e f)
omit [CharZero F] in
theorem Few.mono {T : Finset ι} (k : Few D S d) (e : T⊆S) : Few D T d :=
  fun Γ _ v h => (card_le_card (filter_subset_filter _ e)).trans (k Γ v h)

end Axis
