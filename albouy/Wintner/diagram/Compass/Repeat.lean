module

public import Compass.Apex
public import Compass.Tail
public import VelocityTriangle.Required

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
lemma swap_edges (a : All i j k l)
    (h : edge u k i=edge u l i) (g : edge u k j=edge u l j) :
    ∀ r t,edge u (Equiv.swap k l r) (Equiv.swap k l t)=edge u r t := by
  have w : edge u i k=edge u i l := (edge_comm _ _ _).trans (h.trans (edge_comm _ _ _))
  have b : edge u j k=edge u j l := (edge_comm _ _ _).trans (g.trans (edge_comm _ _ _))
  have c : edge u k l=edge u l k := edge_comm _ _ _
  have d : edge u k k=edge u l l := by simp only [edge,sub_self,zero_dotProduct]
  intro r t
  rcases a.cases r with x|x|x|x <;> rcases a.cases t with y|y|y|y <;> rw [x,y] <;>
    simp only [Equiv.swap_apply_of_ne_of_ne a.ik a.il,Equiv.swap_apply_of_ne_of_ne a.jk a.jl,
      Equiv.swap_apply_left,Equiv.swap_apply_right,h,g,w,b,c,d]

lemma apex_iff (a : All i j k l) (h : u j=u i)
    (p : (u k-u i) ⨯₃ (u l-u i)≠0) :
    Pass m u ↔ m k=m l ∧ len (u k-u i)=len (u l-u i) := by
  refine ⟨fun r=>exchange a h p r.moves,?_⟩
  rintro ⟨w,z⟩
  have c := edge_match.mpr z
  have y : edge u k j=edge u l j := by simpa only [edge,h] using c
  refine ⟨?_,Equiv.swap k l,⟨k,?_⟩,Equiv.swap_apply_self k l,?_,swap_edges a c y⟩
  · let n:=(u k-u i) ⨯₃ (u l-u i)
    have t : ∀ r,(u r-u i) ⬝ᵥ n=0 := by
      intro r
      rcases a.cases r with g|g|g|g <;> rw [g]
      · rw [sub_self,zero_dotProduct]
      · rw [h,sub_self,zero_dotProduct]
      · exact dot_self_cross _ _
      exact dot_cross_self _ _
    refine ⟨n,p,fun r s=>?_⟩
    rw [show u r-u s=u r-u i-(u s-u i) by abel,sub_dotProduct,t,t,sub_zero]
  · rw [Equiv.swap_apply_left]
    intro e
    exact p (by rw [e,cross_self])
  intro r
  by_cases q : r=k
  · rw [q,Equiv.swap_apply_left,w]
  by_cases q' : r=l
  · rw [q',Equiv.swap_apply_right,w]
  rw [Equiv.swap_apply_of_ne_of_ne q q']

/-- Label the apex twice, in slots 0 and 1, and the two other vertices
in slots 2 and 3. The test does not assume the masses at the apex equal. -/
theorem repeated (g : 0<G) (p : ∀ i,0<m i) (e : Fin 4 ≃ Label) (h : u (e 1)=u (e 0))
    (z : (u (e 2)-u (e 0)) ⨯₃ (u (e 3)-u (e 0))≠0) :
    Realizable G m u ↔ Pass m u := by
  have a : All (e 0) (e 1) (e 2) (e 3) := by
    constructor <;> exact e.injective.ne (by decide)
  rw [apex_iff a h z]
  exact VelocityTriangle.criterion e g p u h z

end Compass
