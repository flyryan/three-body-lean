module

public import Compass.Apex

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- In order, the six transpositions and three pairs of disjoint transpositions. -/
def nine : List (Label → Label) :=
  [![1,0,2,3],![2,1,0,3],![3,1,2,0],![0,2,1,3],![0,3,2,1],![0,1,3,2],
   ![1,0,3,2],![2,3,0,1],![3,2,1,0]]

set_option maxHeartbeats 2000000 in
private theorem enumeration : ∀ a b c d : Label,
    let f : Label → Label := ![a,b,c,d]
    ((∀ i,f (f i)=i) ∧ (∃ i,f i≠i) ↔
      nine.any (fun r=>decide (r 0=a ∧ r 1=b ∧ r 2=c ∧ r 3=d))=true) := by
  decide +kernel

theorem nine_iff (f : Label → Label) :
    f∈nine ↔ Function.Involutive f ∧ (∃ i,f i≠i) := by
  have e : (![f 0,f 1,f 2,f 3] : Label → Label) = f := by
    funext i;fin_cases i <;> rfl
  have q:=enumeration (f 0) (f 1) (f 2) (f 3)
  dsimp only at q
  rw [e,List.any_eq_true] at q
  rw [←iff_comm,Function.Involutive,q]
  constructor
  · rintro ⟨r,h,t⟩
    obtain ⟨a,b,c,d⟩:=of_decide_eq_true t
    have z : r=f := by
      funext i
      fin_cases i
      · exact a
      · exact b
      · exact c
      exact d
    rwa [←z]
  intro w
  exact ⟨f,w,decide_eq_true ⟨rfl,rfl,rfl,rfl⟩⟩

end Compass
