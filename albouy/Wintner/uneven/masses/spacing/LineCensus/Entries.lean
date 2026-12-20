module

public import LineCensus.Twelve

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

variable {π : Order} {X Y m : Four.Label→ℝ} {G κ : ℝ}

def Entry (m : Four.Label→ℝ) (π : Order) (X : Four.Label→ℝ) : Prop :=
  StrictMono (X ∘ π) ∧ ∃ a, Steady m X a

lemma ordered {X : Four.Label→ℝ} (h : StrictMono (X ∘ π)) (i j : Four.Label) :
    X i<X j ↔ π.symm i<π.symm j := by
  simpa using (h.lt_iff_lt (a:=π.symm i) (b:=π.symm j))

lemma Entry.same (p : ∀ i,0<m i) (h : Entry m π X) (k : Entry m π Y) :
    lengths X=lengths Y := by
  obtain ⟨a,r,d⟩:=h
  obtain ⟨b,s,f⟩:=k
  have g : Chamber X Y:=fun i j=>(ordered a i j).trans (ordered b i j).symm
  obtain ⟨l,t,hl,v⟩:=unique_line p (X:=X) (Y:=Y)
    (fun _ _ e=>π.symm.injective (a.injective (by simpa using e)))
    (fun _ _ e=>π.symm.injective (b.injective (by simpa using e))) g d f
  funext i j
  rw [lengths,lengths,v i,v j,v 0,v 1,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,
    ←mul_sub,←mul_sub,abs_mul,abs_mul,abs_of_pos hl,mul_div_mul_left _ _ hl.ne']

def candidate (m : Four.Label→ℝ) (π : Order) : MetricTable :=
  if h : ∃ X, Entry m π X then lengths h.choose else 0

lemma Entry.unique (p : ∀ i,0<m i) (h : Entry m π X) : lengths X=candidate m π := by
  have e : ∃ Y, Entry m π Y:=⟨X,h⟩
  rw [candidate,dite_eq_left e]
  exact Entry.same p h e.choose_spec

lemma remove_gravity (g : 0<G) (h : Steady (fun i=>G*m i) X κ) :
    Steady m X (κ/G) := by
  have a (i : Four.Label) : draw (fun j=>G*m j) X i=G*draw m X i := by
    simp only [draw,Finset.mul_sum,mul_assoc]
  intro i j
  have b:=h i j
  unfold defect at b ⊢
  rw [a,a] at b
  field_simp
  linarith

/-- One slot for each ordering up to reversal, omitting palindromic mass orders. -/
def pool (m : Four.Label→ℝ) := orders.filter fun π : Order=>¬PairedOrder (m ∘ π)

def remaining (m : Four.Label→ℝ) := (pool m).image (candidate m)

theorem bound (m : Four.Label→ℝ) : (remaining m).card ≤ 12 := by
  rw [←twelve]
  exact Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))

end LineCensus
