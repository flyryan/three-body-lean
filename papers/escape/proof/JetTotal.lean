import Adjoin
import Normal
import Mathlib.Order.Zorn

/-! Extending a partial differential graph to all of the ambient field.
Only characteristic zero is needed. -/
namespace Three.Jet
noncomputable section
variable {F : Type*} [Field F]

def graph (J : Jet F) : Set (F × F) := {u | J.atPair u.1 u.2}

lemma upper (c : Set (Set (F × F))) (sub : ∀ m ∈ c, ∃ J : Jet F, J.graph=m)
    (chain : IsChain (· ⊆ ·) c) (ne : c.Nonempty) :
    ∃ M : Jet F, ∀ m ∈ c, m ⊆ M.graph := by
  let r (a b : F) := ∃ J : Jet F, J.graph ∈ c ∧ J.atPair a b
  have common {a b u v} (h : r a b) (k : r u v) :
      ∃ J : Jet F, J.graph ∈ c ∧ J.atPair a b ∧ J.atPair u v := by
    obtain ⟨J,hj,h⟩ := h
    obtain ⟨K,hk,k⟩ := k
    by_cases e : J.graph = K.graph
    · exact ⟨K,hk,show (a,b) ∈ K.graph from e ▸ (show (a,b) ∈ J.graph from h),k⟩
    rcases chain hj hk e with le|le
    · exact ⟨K,hk,le (show (a,b) ∈ J.graph from h),k⟩
    · exact ⟨J,hj,h,le (show (u,v) ∈ K.graph from k)⟩
  let M : Jet F := {
    atPair := r
    one := by
      obtain ⟨m,hm⟩ := ne
      obtain ⟨J,rfl⟩ := sub m hm
      exact ⟨J,hm,J.one⟩
    add := by
      intro _ _ _ _ h k
      obtain ⟨J,hj,h,k⟩ := common h k
      exact ⟨J,hj,J.add h k⟩
    neg := by
      rintro _ _ ⟨J,hj,h⟩
      exact ⟨J,hj,J.neg h⟩
    mul := by
      intro _ _ _ _ h k
      obtain ⟨J,hj,h,k⟩ := common h k
      exact ⟨J,hj,J.mul h k⟩
    atZero := by
      rintro _ ⟨J,_,h⟩
      exact J.atZero h
  }
  refine ⟨M,?_⟩
  intro m hm u hu
  obtain ⟨J,rfl⟩ := sub m hm
  exact ⟨J,hm,hu⟩

theorem total [CharZero F] (J : Jet F) :
    ∃ D : F → F, Law D ∧ ∀ a b, J.atPair a b → D a=b := by
  let S : Set (Set (F × F)) := {s | ∃ K : Jet F, K.graph=s}
  have up (c) (sub : c ⊆ S) (chain : IsChain (· ⊆ ·) c) (ne : c.Nonempty) :
      ∃ m ∈ S, ∀ u ∈ c, u ⊆ m := by
    obtain ⟨M,h⟩ := upper c (fun _ h => sub h) chain ne
    exact ⟨M.graph,⟨_,rfl⟩,h⟩
  obtain ⟨m,sub,max⟩ := zorn_subset_nonempty S up J.graph ⟨_,rfl⟩
  obtain ⟨M,rfl⟩ := max.prop
  have all (x : F) : ∃ y, M.atPair x y := by
    obtain ⟨y,h⟩ := M.admits_some x
    have le : M.graph ⊆ (M.adj h).graph := fun _ e => M.extend h e
    have rev : (M.adj h).graph ⊆ M.graph := max.2 (show (M.adj h).graph ∈ S from ⟨_,rfl⟩) le
    exact ⟨y,rev (show (x,y) ∈ (M.adj h).graph from M.root_pair h)⟩
  choose D h using all
  refine ⟨D,⟨fun a b => M.unique (h _) (M.add (h a) (h b)),
    fun a b => M.unique (h _) (M.mul (h a) (h b))⟩,?_⟩
  exact fun a b k => M.unique (h _) (sub (show (a,b) ∈ J.graph from k))

#print axioms total
end
end Three.Jet
