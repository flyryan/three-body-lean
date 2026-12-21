module

public import LineMoment.Choose

@[expose] public section
noncomputable section
namespace LineMoment
open Four Tilt Horizon Beam Strait Firth Set Filter Topology
open scoped Matrix Classical
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ G μ : ℝ}
open EqualStep LineCensus

def Possible (M : Label→ℝ) (u : Row Label ℝ) (β : ℝ) : Prop :=
  ∃ T q v b,Separate M (Ioi T) q v u ∧ Gives M q u b ∧
    (∀ t∈Ioi T,leanOn (q t)) ∧ ¬Plane (Ioi T) q ∧ Slope u b β

/-- An actual future with these velocities exists for each prescribed
signed shear, including all five exceptional numbers. -/
theorem every (g : 0<G) (hm : ∀ i,0<m i) (d : Straight u) (e : Apart u)
    (p : PairedOrder m) (h : Echoes u) (β : ℝ) : Possible (fun i=>G*m i) u β := by
  obtain ⟨b,a,hb,w⟩:=choose d e h β
  obtain ⟨T,q,v,s,l,f,np⟩:=build g hm p e h hb w
  exact ⟨T,q,v,b,s,l,f,np,a⟩

/-- For each ordered collinear velocity diagram, the possible shears are
either the entire real line or contained in a specific set of five values.
In the first case the masses and velocities reverse together. -/
theorem exact_order (g : 0<G) (hm : ∀ i,0<m i) (d : Straight u)
    (r : StrictMono (fun i=> u i ⬝ᵥ x)) (n : ¬exceptional β) :
    Possible (fun i=>G*m i) u β ↔ (m 0=m 3 ∧ m 1=m 2) ∧ u 1+u 2=u 3+u 0 := by
  constructor
  · rintro ⟨T,q,v,b,s,l,f,np,a⟩
    obtain ⟨p,eu,_,_⟩:=ordered g hm s ((eventually_gt_atTop T).mono f) np l a n r
    exact ⟨p,eu.sum 2⟩
  rintro ⟨p,h⟩
  refine every g hm d (fun i j a k=>a (r.injective (congrArg (· ⬝ᵥ x) k))) p ?_ β
  rw [Echoes,eq_sub_of_add_eq h.symm]
  abel

theorem all_iff (g : 0<G) (hm : ∀ i,0<m i) (d : Straight u)
    (r : StrictMono (fun i=> u i ⬝ᵥ x)) :
    (∀ β,Possible (fun i=>G*m i) u β) ↔ PairedOrder m ∧ Echoes u := by
  constructor
  · intro h
    obtain ⟨p,H⟩:=(exact_order g hm d r (β:=1) (by norm_num [exceptional])).mp (h 1)
    refine ⟨p,?_⟩
    rw [Echoes,eq_sub_of_add_eq H.symm]
    abel
  rintro ⟨p,h⟩
  exact every g hm d (fun i j a k=>a (r.injective (congrArg (· ⬝ᵥ x) k))) p h

end LineMoment
