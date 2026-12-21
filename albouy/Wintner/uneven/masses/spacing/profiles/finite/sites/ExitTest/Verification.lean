module

public import ExitTest.Witness
public import ExitTest.Equations

@[expose] public section
noncomputable section
namespace ExitTest

open Set
variable {σ : Type} {D : FieldLaw σ} {s p : Poly σ}

namespace Certificate
variable {c : Certificate σ}

def prefixList (c : Certificate σ) := (List.range (c.top+1)).map c.atRow

/-- Only the finite polynomial identities in Valid have to be supplied.
The continuation is used exclusively to connect to the infinite recursion
that proved termination. -/
theorem extend (h : c.Valid D s p) (x : ∀ u, Ready D s u) :
    ∃ r : Route D s p, (List.range (r.top+1)).map r.member=c.prefixList := by
  choose f hf using fun u => (x u : ∃ v, Link D s u v)
  let m : ℕ→Poly σ := fun i =>
    if i ≤ c.top then c.atRow i else f^[i-(c.top+1)] c.last
  have b (i : ℕ) (a : i≤c.top+1) : m i=c.atRow i := by
    rcases a.eq_or_lt with e|e
    · rw [e,c.at_top]
      simp [m]
    simp only [m,ite_eq_left (Nat.le_of_lt_succ e)]
  have w (i : Fin (c.top+1)) : m i=c.row i :=
    (b _ i.isLt.le).trans (c.on_row i)
  have y (i : ℕ) : Link D s (m i) (m (i+1)) := by
    by_cases a : i≤c.top
    · let j : Fin (c.top+1) := ⟨i,Nat.lt_succ_iff.mpr a⟩
      change Link D s (m j.val) (m (i+1))
      rw [w,b _ (Nat.succ_le_succ a)]
      exact word_iff.mpr ⟨_,h.2 j⟩
    have z : ¬i+1≤c.top := by omega
    have d : i+1-(c.top+1)=i-(c.top+1)+1 := by omega
    simp only [m,ite_eq_right a,ite_eq_right z,d,Function.iterate_succ_apply']
    exact hf _
  have a : m (c.top+1) ∈ Ideal.span (m '' Iic c.top) := by
    rw [b _ le_rfl,c.at_top,range_iff]
    apply (Submodule.mem_span_range_iff_exists_fun (Poly σ)).mpr
    refine ⟨c.mul,?_⟩
    simp only [smul_eq_mul,w,last]
  let r : Route D s p := ⟨m,(b _ (Nat.zero_le _)).trans h.1,y,c.top,a⟩
  refine ⟨r,?_⟩
  apply List.map_congr_left
  intro i e
  exact b i (List.mem_range.mp e).le

end Certificate

variable {ι : Type} [Fintype ι]

def Verified (c : Certificate (Name ι)) :=
  c.Valid (action ι) (invTime ι) (test ι)
def equations (c : Certificate (Name ι)) :=
  c.prefixList.flatMap coefficients

theorem exists_verified (ι : Type) [Fintype ι] : ∃ c : Certificate (Name ι), Verified c :=
  Certificate.exists_valid (Classical.choice (stops (test ι)))

theorem Verified.route {c : Certificate (Name ι)} (h : Verified c) :
    ∃ r : Route (action ι) (invTime ι) (test ι), checklist _ r=c.prefixList :=
  Certificate.extend h (coordinates time_rule certifiable)

end ExitTest
