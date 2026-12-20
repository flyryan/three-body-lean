module

public import LineBalance.Threshold

@[expose] public section
noncomputable section
namespace LineBalance
open Four LineCensus Set
open scoped Matrix Classical

variable {X m n : Label→ℝ} {κ ρ a b c t : ℝ}

variable {S T : Finset ℝ}

lemma anywhere (h : OptionAt m a b c) : ¬LineOpen.Restriction m := by
  rintro u
  obtain ⟨G,g,I,q,v,z,x,s,l,w,f,e,-⟩:=h
  have j : x≠0 := by
    intro h₀
    rw [h₀,zero_dotProduct] at e
    exact zero_ne_one e
  exact w (u g (fun i=>pos_of_mul_pos_right (s.run.mass i) g.le) s.run.open_time s.run.interval s.run.apart s.run.first
    (fun t ht i=>by rw [←Four.acceleration_formula]; exact hasDerivAt_pi.mp (s.run.second t ht) i)
    s.late s.away s.limit l ⟨x,j,fun i k=>⟨_,f i k⟩⟩)

/-- Number of seven-tuples, four ordered masses and three consecutive
velocity gaps, admitting a turn for some motion and gravity. -/
def joint (S T : Finset ℝ) :=
  ∑ m ∈ LineOpen.cube (n:=4) S,(accepted m T).card

theorem exact_part (p : ∀ x∈S,0<x) (q : ∀ y∈T,0<y) :
    (∑ m ∈ matched S,(accepted m T).card)=S.card^2*T.card^2 := by
  calc
    _= ∑ _m ∈ matched S, T.card^2 := by
      refine Finset.sum_congr rfl fun m i=>?_
      obtain ⟨h,f⟩:=in_matched.mp i
      exact full (fun j=>p _ (h j)) f T q
    _= _:=by rw [Finset.sum_const,matched_card,smul_eq_mul]

lemma outside_small (m : Label→ℝ) (s : m ∈ LineOpen.cube S) (k : m∉matched S)
    (p : ∀ x∈S,0<x) (T : Finset ℝ) :
    (accepted m T).card ≤ if m∈LineOpen.possible S then T.card else 0 := by
  have r : ∀ j,m j∈S:=Fintype.mem_piFinset.mp s
  split
  · exact sparse (fun j=>p _ (r j)) (fun f=>k (in_matched.mpr ⟨r,f⟩)) _
  rename_i u
  have z : accepted m T=∅:= by
    apply Finset.eq_empty_of_forall_notMem
    rintro ⟨a,b,c⟩ i
    exact u (Finset.mem_filter.mpr ⟨s,anywhere (member.mp i).2.2.2⟩)
  rw [z,Finset.card_empty]

theorem remainder (p : ∀ x∈S,0<x) (T : Finset ℝ) :
    (∑ m ∈ (LineOpen.cube (n:=4) S \ matched S),(accepted m T).card) ≤
    (LineOpen.possible S).card*T.card := by
  calc
    _ ≤ ∑ m ∈ (LineOpen.cube (n:=4) S \ matched S),
        if m∈LineOpen.possible S then T.card else 0 := by
      refine Finset.sum_le_sum fun m h=>?_
      obtain ⟨s,k⟩:=Finset.mem_sdiff.mp h
      exact outside_small m s k p T
    _ ≤ _:= by
      rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      exact Finset.card_le_card fun _ i=>(Finset.mem_filter.mp i).2

theorem total (p : ∀ x∈S,0<x) (q : ∀ y∈T,0<y) :
    S.card^2*T.card^2 ≤ joint S T ∧
      joint S T ≤ S.card^2*T.card^2+(LineOpen.possible S).card*T.card := by
  have d : matched S ⊆ LineOpen.cube S:=by
    intro m k
    exact Fintype.mem_piFinset.mpr (in_matched.mp k).1
  unfold joint
  rw [←Finset.sum_sdiff d,exact_part p q,add_comm]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (remainder p T) _⟩

end LineBalance
