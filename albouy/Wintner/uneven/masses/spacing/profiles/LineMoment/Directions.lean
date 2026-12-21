module

public import LineMoment.Tests
public import LinePack.Sort

@[expose] public section
noncomputable section
namespace LineMoment
open Four
open scoped Matrix Classical
variable {u v p q : ℝ} {m X Y Z : Label → ℝ}
open Beam Strait
variable {d t a b : ℝ} {w : Label→ℝ}

lemma twin (σ : Equiv.Perm Label)
    (x : X (σ 3)-X (σ 2)=X (σ 1)-X (σ 0))
    (y : Y (σ 3)-Y (σ 2)=Y (σ 1)-Y (σ 0)) :
    (dirs X Y).card≤4 := by
  let r := fun i j=>rel X Y (σ i) (σ j)
  let S : Finset ℝ := {r 0 1,r 0 2,r 0 3,r 1 2}
  have e : r 2 3=r 0 1 := by unfold r rel;rw [x,y]
  have g : r 1 3=r 0 2 := by
    unfold r rel
    rw [show X (σ 3)-X (σ 1)=X (σ 2)-X (σ 0) by linarith,
      show Y (σ 3)-Y (σ 1)=Y (σ 2)-Y (σ 0) by linarith]
  have forward (i j : Label) (l : i<j) : r i j∈S := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · exact .inr (.inl g)
    · exact .inl e
  have sub : dirs X Y ⊆ S := by
    intro k hk
    obtain ⟨⟨i,j⟩,hj,rfl⟩ := Finset.mem_image.mp hk
    have ne : i≠j := (Finset.mem_offDiag.mp hj).2.2
    obtain ⟨i,rfl⟩:=σ.surjective i
    obtain ⟨j,rfl⟩:=σ.surjective j
    rcases lt_or_gt_of_ne (show i≠j from fun h=>ne (congrArg σ h)) with a|a
    · exact forward i j a
    change r i j∈S
    rw [show r i j=r j i by unfold r rel; rw [←neg_div_neg_eq,neg_sub,neg_sub]]
    exact forward j i a
  apply (Finset.card_le_card sub).trans
  unfold S
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  simp

theorem four_dirs (hm : ∀ i,0<m i) {L : Grid Label}
    (h : Plot X Y L) (k : Lower m X Y L 4) : (dirs X Y).card≤4 := by
  obtain ⟨σ,s⟩:=LinePack.arrange _ h.sep
  obtain ⟨a,b,_⟩:=reflection h k hm σ s
  exact twin σ a b

end LineMoment
