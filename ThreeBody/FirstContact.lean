module

public import ThreeBody.BrakeContinue
public import ThreeBody.Eject

/-! # A finite and unique first lineup for every release from a triangle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

/-- First collinearity includes a binary collision or a total collapse.
Only positions are required at that instant. -/
structure FirstContact (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop
    extends Contact M T q v where
  line : lineup (q T)

theorem FirstLine.first (H : FirstLine M T q v) : FirstContact M T q v :=
  ⟨H.contact,(line_iff _).mpr H.not_triangle⟩

theorem first_contact [CompleteSpace E] (M : Masses) (h : triangle Q) :
    ∃ q v, q 0 = Q ∧ FirstContact M (horizon M Q) q v := by
  obtain ⟨q,v,h₀,H⟩ := maximal M h
  refine ⟨q,v,h₀,H,(line_iff _).mpr ?_⟩
  intro ht
  have hh := H.more ht
  rw [h₀] at hh
  exact lt_irrefl _ hh

lemma Contact.agree (H : Contact M T q v) (G : Contact M S p w) (he : q 0 = p 0)
    (ht : t ∈ Ico 0 T) (hs : t < S) : phase q v t = phase p w t := by
  obtain ⟨u,hu,A⟩ := H.before ht
  obtain ⟨r,hr,B⟩ := G.before ⟨ht.1,hs⟩
  exact A.agree B he hu hr.2

theorem Contact.positions_agree (H : Contact M T q v) (G : Contact M S p w)
    (he : q 0 = p 0) (ht : T ≤ S) : EqOn q p (Icc 0 T) := by
  have hd : EqOn q p (Ico 0 T) :=
    fun _ hu => congrArg Prod.fst (H.agree G he hu (hu.2.trans_le ht))
  exact hd.of_subset_closure H.continuous (G.continuous.mono (Icc_subset_Icc le_rfl ht))
    Ico_subset_Icc_self (by rw [closure_Ico H.time.ne])

theorem FirstContact.latest (H : FirstContact M T q v) (G : Contact M S p w)
    (he : q 0 = p 0) : S ≤ T := by
  by_contra! h
  have hh : q T = p T := H.positions_agree G he h.le (right_mem_Icc.mpr H.time.le)
  have hn := (line_iff _).mp H.line
  rw [hh] at hn
  exact hn (G.rank T ⟨H.time.le,h⟩)

theorem FirstContact.unique (H : FirstContact M T q v) (G : FirstContact M S p w)
    (he : q 0 = p 0) : T = S ∧ EqOn q p (Icc 0 T) ∧ EqOn v w (Ico 0 T) := by
  have ht := le_antisymm (G.latest H.toContact he.symm) (H.latest G.toContact he)
  exact ⟨ht,H.positions_agree G.toContact he ht.le,
    fun _ hu => congrArg Prod.snd (H.agree G.toContact he hu (hu.2.trans_le ht.le))⟩

theorem FirstContact.time_eq [CompleteSpace E] (H : FirstContact M T q v) :
    T = horizon M (q 0) := by
  obtain ⟨p,w,he,G⟩ := first_contact M (H.rank 0 (left_mem_Ico.mpr H.time))
  exact (H.unique G he.symm).1

/-- Final distances are read with their size retained. -/
theorem FirstContact.recover (H : FirstContact M T q v) (G : FirstContact M S p w)
    (hm : SameDistances (q T) (p S)) (he : M.energyOf (q 0) (v 0) = M.energyOf (p 0) (w 0)) :
    T = S ∧ SameDistances (q 0) (p 0) ∧ ∀ t ∈ Icc 0 T, SameDistances (q t) (p t) :=
  H.toContact.recover G.toContact hm he

end ThreeBody.Release
