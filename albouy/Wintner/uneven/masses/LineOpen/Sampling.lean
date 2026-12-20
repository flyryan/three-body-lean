module

public import LineOpen.Cube
public import LineOpen.Neighborhood

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}

open MvPolynomial

/-- All four labels are drawn from the same finite list, with replacement. -/
def possible (S : Finset ℝ) : Finset (Vec ℝ) :=
  (cube (n:=4) S).filter (fun m=>¬Restriction m)

lemma possible_in (S : Finset ℝ) (m : Vec ℝ) (h : m∈possible S) :
    (∀ i,m i∈S) ∧ ¬Restriction m :=
  ⟨Fintype.mem_piFinset.mp (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩

lemma same {m n : Vec ℝ} {a : ℝ} (hm : m 0=a) (hn : n 0=a) (h : a≠0)
    (e : ratios m=ratios n) : m=n := by
  funext i
  refine Fin.cases (hm.trans hn.symm) (fun j=>?_) i
  have r := congrFun e j
  unfold ratios at r
  rw [hm,hn] at r
  exact (div_left_inj₀ h).mp r

def missed (P : Equation) (S : Finset ℝ) :=
  (cube (n:=4) S).filter (fun m=>m∉region P)

lemma slice_count {P : Equation} (hp : P≠0)
    (S : Finset ℝ) (a : ℝ) (ha : a ≠ 0) :
    ((missed P S).filter (fun m=>m 0=a)).card ≤ degree P*S.card^2 := by
  let T := S.image (fun x=>x/a)
  have h := finite_count P hp T
  refine le_trans ?_ (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Finset.card_image_le _)))
  refine Finset.card_le_card_of_injOn ratios ?_ ?_
  · intro m hm
    obtain ⟨b,r⟩:=Finset.mem_filter.mp hm
    obtain ⟨d,k⟩:=Finset.mem_filter.mp b
    have j := Fintype.mem_piFinset.mp d
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩
    · intro i
      exact Finset.mem_image.mpr ⟨m i.succ,j _,by rw [ratios,r]⟩
    · exact Classical.byContradiction (fun e=>k ⟨r.symm ▸ ha,e⟩)
  · intro m hm n hn e
    exact same (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hn).2 ha e

lemma grid_count {P : Equation} (hp : P≠0) (S : Finset ℝ) (hs : ∀ a∈S,0<a) :
    (missed P S).card ≤ degree P*S.card^3 := by
  let f (a : ℝ) := (missed P S).filter (fun m=>m 0=a)
  have r : missed P S ⊆ S.biUnion f := by
    intro m hm
    exact Finset.mem_biUnion.mpr ⟨m 0,Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 _,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  refine (Finset.card_le_card r).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _a∈S, degree P*S.card^2 :=
      Finset.sum_le_sum fun a ha=>slice_count hp S a (hs a ha).ne'
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id];ring

/-- There is a universal constant C. For H positive mass options, at most
C H³ of the H⁴ ordered quadruples can support even one turning example
in this class. Spacings, gravity and the motion may all vary. -/
theorem sampling : ∃ C : ℕ, ∀ S : Finset ℝ, (∀ x∈S,0<x) →
    (possible S).card ≤ C*S.card^3 := by
  obtain ⟨P,hp,g⟩:=restriction
  refine ⟨degree P,fun S hs=>?_⟩
  refine le_trans (Finset.card_le_card ?_) (grid_count hp S hs)
  intro m hm
  obtain ⟨k,d⟩:=Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨k,fun j=>d (g m j.2)⟩

end LineOpen
