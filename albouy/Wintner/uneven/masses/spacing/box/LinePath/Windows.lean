module

public import LinePath.Diagrams

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Polynomial
variable {n k m : ℕ} {flat : Prop} {d : Seed ℝ}

/-- Disjoint sign changes with a verified conclusion at every point of each interval. -/
def Crossing (n : ℕ) (F : ℝ→ℝ) (Ck : ℝ→Prop) : Prop :=
  ∃ L R : Fin n→ℝ, (∀ i, L i ≤ R i ∧ F (L i) * F (R i) < 0 ∧
    ∀ t∈Icc (L i) (R i), Ck t) ∧ ∀ i j, i<j → R i < L j

theorem exhaustive {F : ℝ→ℝ} {Ck : ℝ→Prop} (n0 : 0<n)
    (d : Everywhere n F) (g : Crossing n F Ck) {t : ℝ} (h : F t=0) : Ck t := by
  obtain ⟨p,deg,ev⟩:=d
  obtain ⟨L,R,s,order⟩:=g
  have hp : p≠0 := by
    intro he
    have y:=(s ⟨0,n0⟩).2.1
    simp [ev,he] at y
  have c : Continuous F := (funext ev : F=(fun x=>p.eval x)) ▸ p.continuous
  have finds (i : Fin n) : ∃ v∈Icc (L i) (R i), F v=0 := by
    obtain ⟨k,q,-⟩:=s i
    rcases mul_neg_iff.mp q with ⟨a,b⟩|⟨a,b⟩
    · exact intermediate_value_Icc' k c.continuousOn (show 0∈Icc _ _ from ⟨b.le,a.le⟩)
    · exact intermediate_value_Icc k c.continuousOn (show 0∈Icc _ _ from ⟨a.le,b.le⟩)
  choose z iz ez using finds
  have inc : StrictMono z := fun i j h=>lt_of_le_of_lt (iz i).2
    (lt_of_lt_of_le (order i j h) (iz j).1)
  have incl : Finset.univ.image z ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ((ev _).symm.trans (ez i)))
  have eq : Finset.univ.image z=p.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le incl
    rw [Finset.card_image_of_injective _ inc.injective,Finset.card_univ,Fintype.card_fin]
    exact p.roots.toFinset_card_le.trans ((card_roots' p).trans deg)
  have ht : t ∈ p.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ((ev _).symm.trans h))
  rw [←eq] at ht
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ht
  exact (s i).2.2 _ (iz i)

end LinePath
