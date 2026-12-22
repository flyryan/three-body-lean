import ExitLowestFinal

/-! A tail filter insensitive to isolated zeros. -/
namespace Three.ExitGerm
noncomputable section
open Filter Topology Set ExitLift 
variable {f g h p q : ℝ → ℝ} {s t : ℝ}


def far (O : Set ℝ) : Prop :=
  ∃ b : ℝ, ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ Ioi b →
    ∃ W : Set ℝ, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ W ⊆ O

def base : Filter ℝ where
  sets := {O | far O}
  univ_sets := ⟨0,fun V hv ne _=>⟨V,hv,ne,Subset.rfl,subset_univ _⟩⟩
  sets_of_superset := by
    rintro A B ⟨a,p⟩ l
    refine ⟨a,fun V v n i=>?_⟩
    obtain ⟨W,w,m,j,k⟩:=p V v n i
    exact ⟨W,w,m,j,k.trans l⟩
  inter_sets := by
    rintro A B ⟨a,p⟩ ⟨b,q⟩
    refine ⟨max a b,fun V v n i=>?_⟩
    obtain ⟨W,w,m,j,k⟩:=p V v n (i.trans (Ioi_subset_Ioi (le_max_left _ _)))
    obtain ⟨Z,z,o,e,f⟩:=q W w m (j.trans (i.trans (Ioi_subset_Ioi (le_max_right _ _))))
    exact ⟨Z,z,o,e.trans j,subset_inter (e.trans k) f⟩

instance proper : base.NeBot := by
  rw [neBot_iff]
  intro e
  have u : ∅ ∈ base := by rw [e];exact mem_bot
  obtain ⟨b,h⟩:=u
  obtain ⟨W,_,⟨x,m⟩,_,j⟩:=h (Ioi b) isOpen_Ioi nonempty_Ioi Subset.rfl
  exact j m

def point : Ultrafilter ℝ := Ultrafilter.of base
abbrev F := (point : Filter ℝ)
lemma fine : F ≤ base := Ultrafilter.of_le _
lemma tail : F ≤ (atTop : Filter ℝ) := by
  refine le_trans fine ?_
  intro O u
  obtain ⟨b,h⟩:=mem_atTop_sets.mp u
  exact ⟨b,fun V v n i=>⟨V,v,n,Subset.rfl,fun x t=>h x (le_of_lt (i t))⟩⟩

end
end Three.ExitGerm
