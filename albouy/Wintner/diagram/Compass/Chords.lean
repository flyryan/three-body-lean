module

public import Compass.Vector

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- Twice the vector between the midpoints of two disjoint chords. -/
def bridge (i j k l : Label) (u : Row Label ℝ) := u i + u j - (u k + u l)

lemma three_normals (a : All i j k l) :
    row u n = 0 ↔ (u i-u j) ⬝ᵥ n=0 ∧ (u k-u l) ⬝ᵥ n=0 ∧ bridge i j k l u ⬝ᵥ n=0 := by
  rw [row_iff]
  constructor
  · intro r
    refine ⟨r i j,r k l,?_⟩
    rw [bridge,add_sub_add_comm,add_dotProduct,r i k,r j l,add_zero]
  rintro ⟨f,g,h⟩
  simp only [bridge,sub_dotProduct,add_dotProduct] at f g h
  have w (r : Label) : u r ⬝ᵥ n = u i ⬝ᵥ n := by
    rcases a.cases r with rfl|rfl|rfl|rfl <;> linarith
  intro r s
  rw [sub_dotProduct,w r,w s,sub_self]

lemma flat_from (a : All i j k l) (hn : n≠0)
    (f : (u i-u j) ⬝ᵥ n=0) (g : (u k-u l) ⬝ᵥ n=0)
    (h : bridge i j k l u ⬝ᵥ n=0) : Flat u :=
  ⟨n,hn,row_iff.mp ((three_normals a).mpr ⟨f,g,h⟩)⟩

lemma three_equal (a : All i j k l) :
    (∀ r s,u r-u s=b r-b s) ↔
      u i-u j=b i-b j ∧ u k-u l=b k-b l ∧ bridge i j k l u=bridge i j k l b := by
  constructor
  · intro r
    refine ⟨r i j,r k l,?_⟩
    rw [bridge,bridge,add_sub_add_comm,r i k,r j l,add_sub_add_comm]
  rintro ⟨f,g,h⟩
  unfold bridge at h
  have p : (2:ℝ) • (u k-b k) = (2:ℝ) • (u i-b i) := by
    calc
      _= (2:ℝ) • (u i-b i) - ((u i-u j)-(b i-b j)) +
          ((u k-u l)-(b k-b l)) - ((u i+u j-(u k+u l))-(b i+b j-(b k+b l))) := by module
      _= _ := by rw [f,g,h];abel
  have e : u k-b k=u i-b i := (smul_right_injective _ (by norm_num : (2:ℝ)≠0)) p
  have z (r : Label) : u r-b r=u i-b i := by
    rcases a.cases r with o|o|o|o <;> rw [o]
    · rw [show u j-b j=u i-b i-((u i-u j)-(b i-b j)) by abel,f];abel
    · exact e
    rw [show u l-b l=u k-b k-((u k-u l)-(b k-b l)) by abel,g,sub_self,sub_zero,e]
  intro r s
  rw [show u r-u s=(b r-b s)+((u r-b r)-(u s-b s)) by abel,z r,z s,sub_self,add_zero]

lemma set_chords (a : All i j k l) (x y z : V ℝ) :
    ∃ b : Row Label ℝ, b i-b j=x ∧ b k-b l=y ∧ bridge i j k l b=z := by
  let b : Row Label ℝ := fun r =>
    if r=i then (1/2:ℝ) • (z-y+x) else
    if r=j then (1/2:ℝ) • (z-y-x) else
    if r=k then 0 else -y
  refine ⟨b,?_⟩
  refine ⟨?_,?_,?_⟩ <;>
    simp [bridge,b,a.ij.symm,a.ik.symm,a.il.symm,a.jk.symm,a.jl.symm,a.kl.symm] <;> module

end Compass
