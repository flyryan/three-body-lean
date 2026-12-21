module

public import LineMirror.Spacings

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


open MvPolynomial

def Few (p : Eqn) (N : ℕ) :=
  ∀ (d : Route), (∀ i,(d i).natDegree≤1) →
    ∀ t : ℝ, aeval (atSite d t) p≠0 →
      ∃ S : Finset ℝ, S.card≤N ∧ ∀ r, aeval (atSite d r) p=0 → r∈S

lemma few (p : Eqn) : ∃ N, Few p N := by
  obtain ⟨N,k⟩:=uniform_degree p
  refine ⟨N,fun d h t e=>?_⟩
  have n : aeval d p≠0:=by
    intro z
    exact e (by rw [← LineCurve.pull,z,Polynomial.eval_zero])
  refine ⟨(aeval d p).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (by simpa using k d 1 h)),?_⟩
  intro r u
  rw [Multiset.mem_toFinset,Polynomial.mem_roots n,Polynomial.IsRoot,LineCurve.pull]
  exact u

lemma horizontal (p : Eqn) {N : ℕ} (a : Safe p) (h : Few p N) :
    ∃ S : Finset ℝ, S.card≤N ∧ ∀ r, aeval ![r,(6:ℝ)] p=0 → r∈S := by
  let d : Route:=![Polynomial.X,Polynomial.C 6]
  have z (r : ℝ) : atSite d r= ![r,(6:ℝ)] := by
    funext i
    fin_cases i <;> simp [atSite,d]
  obtain ⟨S,g,t⟩:=h d (by intro i;fin_cases i <;> simp [d]) 3 (by rw [z];exact a.at36)
  exact ⟨S,g,fun r v=>t r (by rw [z];exact v)⟩

lemma vertical (p : Eqn) {N : ℕ} (h : Few p N) (x : ℝ)
    (e : aeval ![x,(6:ℝ)] p≠0) :
    ∃ S : Finset ℝ, S.card≤N ∧ ∀ r, aeval ![x,r] p=0 → r∈S := by
  let d : Route:=![Polynomial.C x,Polynomial.X]
  have z (r : ℝ) : atSite d r= ![x,r] := by
    funext i
    fin_cases i <;> simp [atSite,d]
  obtain ⟨S,g,t⟩:=h d (by intro i;fin_cases i <;> simp [d]) 6 (by rw [z];exact e)
  exact ⟨S,g,fun r v=>t r (by rw [z];exact v)⟩

end

end LineMirror
