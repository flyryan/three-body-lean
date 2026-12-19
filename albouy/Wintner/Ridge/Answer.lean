module

public import Ridge.Sharp

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
variable {m : Label → ℝ} {u b : Row Label ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row Label ℝ}
open Beam Finset
open scoped Classical
open Sail

lemma breakUp_four (w : Changes m u) : breakUp m u := by
  obtain ⟨x,y,h⟩ := w
  refine ⟨id,x,y,?_⟩
  have a (W : Row Label ℝ) (b : V ℝ) : cut id (angle W b)=row W b :=
    funext fun i=>(row_entry' W b i).symm
  rwa [a,a,a]

theorem mass_test {G : ℝ} (g : 0<G) (p : ∀ i,0<m i) :
    (∃ T q v u, Separate (fun i=>G*m i) (Ioi T) q v u ∧
       (∀ t∈Ioi T,Flat (q t)) ∧ ¬Plane (Ioi T) q ∧ Changes (fun i=>G*m i) u ∧
       ∃ z : V ℝ,z≠0 ∧ (∀ i j,(u i-u j) ⬝ᵥ z=0) ∧
        ∀ i,¬Tendsto (altitude m q z i) atTop (𝓝 0)) ↔
    ∃ i j k l,All i j k l ∧ m i=m j ∧ m k=m l := by
  have sc (q : ℝ→Row Label ℝ) z i :
      altitude (fun j=>G*m j) q z i=altitude m q z i := by
    funext t
    simp only [altitude,scale_center g.ne']
  constructor
  · rintro ⟨T,q,v,u,s,w,d,c,z,_,e,t⟩
    obtain ⟨i,j,k,l,h,a,b,_⟩ := two_pairs s ((eventually_gt_atTop T).mono w) d c e
      (fun i=>by rw [sc];exact t i)
    exact ⟨i,j,k,l,h,mul_left_cancel₀ g.ne' a,mul_left_cancel₀ g.ne' b⟩
  rintro ⟨i,j,k,l,h,a,b⟩
  obtain ⟨σ,A,B,r⟩ := Shape.assign h a b
  obtain ⟨T,q,v,s,w,n,c,d⟩ := Shape.realize (fun i=>mul_pos g (p i)) σ
    (congrArg (G*·) A) (congrArg (G*·) B) (mul_le_mul_of_nonneg_left r g.le)
  refine ⟨T,q,v,_,s,w,n,c,Shape.Z,Shape.normal.1,fun i j=>Shape.normal.2 _ _,?_⟩
  intro i
  rw [←sc]
  exact d i

#print axioms Ridge.moving_plane
#print axioms Ridge.crossing
#print axioms Ridge.mass_test

end Ridge
