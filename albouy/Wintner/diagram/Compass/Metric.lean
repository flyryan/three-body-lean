module

public import Compass.Design

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- Six squared relative speeds, with zero diagonal. -/
def edge (u : Row Label ℝ) (i j : Label) : ℝ :=
  (u i-u j) ⬝ᵥ (u i-u j)

lemma difference (x y : V ℝ) (p : x ⬝ᵥ x = y ⬝ᵥ y) :
    (x-y) ⬝ᵥ (x+y)=0 := by
  rw [sub_dotProduct,dotProduct_add,dotProduct_add,p,dotProduct_comm x y]
  ring

lemma symmetry_one (f : Flat u) (a : All i j k l) (p : u i-u j≠0) (r : u k-u l≠0)
    (b : edge u i k=edge u j k) (c : edge u i l=edge u j l) :
    Design (Equiv.swap i j) u := by
  have h :=difference (u i-u k) (u j-u k) b
  have g :=difference (u i-u l) (u j-u l) c
  rw [show u i-u k-(u j-u k)=u i-u j by abel,
    show u i-u k+(u j-u k)=bridge i j k l u-(u k-u l) by unfold bridge;abel,
    dotProduct_sub] at h
  rw [show u i-u l-(u j-u l)=u i-u j by abel,
    show u i-u l+(u j-u l)=bridge i j k l u+(u k-u l) by unfold bridge;abel,
    dotProduct_add] at g
  have o : (u i-u j) ⬝ᵥ (u k-u l)=0 := by linarith
  have w : (u i-u j) ⬝ᵥ bridge i j k l u=0 := by linarith
  obtain ⟨n,hn,t⟩:=f
  have v:=(three_normals a).mp (row_iff.mpr t)
  exact single_design a p r o (aligned p hn v.1 (by rw [dotProduct_comm,o])
    (by rw [dotProduct_comm,w]) v.2.1 v.2.2)

lemma symmetry_two (f : Flat u) (a : All i j k l) (p : u i-u j≠0)
    (b : edge u i k=edge u j l) (c : edge u i l=edge u j k) :
    Design (opposite i k j l) u := by
  by_cases r : bridge i j k l u=0
  · exact center_design a p r
  have h :=difference (u i-u k) (u j-u l) b
  have g :=difference (u i-u l) (u j-u k) c
  rw [show u i-u k-(u j-u l)=u i-u j-(u k-u l) by abel,
    show u i-u k+(u j-u l)=bridge i j k l u by unfold bridge;abel,
    sub_dotProduct] at h
  rw [show u i-u l-(u j-u k)=u i-u j+(u k-u l) by abel,
    show u i-u l+(u j-u k)=bridge i j k l u by unfold bridge;abel,
    add_dotProduct] at g
  have o : (u i-u j) ⬝ᵥ bridge i j k l u=0 := by linarith
  have w : (u k-u l) ⬝ᵥ bridge i j k l u=0 := by linarith
  obtain ⟨n,hn,t⟩:=f
  have v:=(three_normals a).mp (row_iff.mpr t)
  exact double_design a p r o (aligned r hn v.2.2 o w v.1 v.2.1)

end Compass
