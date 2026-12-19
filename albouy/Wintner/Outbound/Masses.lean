module

public import Outbound.Aspect

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
variable {m : Label → ℝ} {u b : Row Label ℝ} {q v : ℝ → Row Label ℝ}
  {a t : ℝ} {I : Set ℝ} {n : V ℝ}

namespace Example


lemma realize (p : ∀ i,0<m i) (σ : Equiv.Perm Label) (w : m (σ.symm 0)=m (σ.symm 1)) :
    ∃ T q v, Separate m (Ioi T) q v (U ∘ σ) ∧ Gives m q (U ∘ σ) (B ∘ σ) ∧
      (∀ t∈Ioi T, Flat (q t)) ∧ ¬Plane (Ioi T) q ∧ Changes m (U ∘ σ) := by
  have e : Apart (U ∘ σ) := fun i j h => distinct _ _ (σ.injective.ne h)
  obtain ⟨T,q,v,s,g⟩ := prescribe p e (B ∘ σ)
  refine ⟨T,q,v,s,g,?_,?_,?_⟩
  · have d := s.symmetric g 0 (action_mass w)
      (action_preserve.mpr paired.1) (action_preserve.mpr paired.2)
    intro t ht
    have k : Linked (action σ) X false ((q t ∘ σ.symm) ∘ σ) := by
      simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using (d t ht).1
    obtain ⟨n,l,a⟩ := flat ((action_preserve (σ:=σ) (u:=q t ∘ σ.symm)).mp k)
    refine ⟨n,l,fun i j=>?_⟩
    simpa using a (σ i) (σ j)
  · intro l
    obtain ⟨n,a,b,c⟩ := necessary s g l
    refine not_plane a (row_iff.mpr ?_) (row_iff.mpr ?_)
    · intro i j
      simpa using row_iff.mp b (σ.symm i) (σ.symm j)
    intro i j
    simpa using row_iff.mp c (σ.symm i) (σ.symm j)
  apply change_labels
  refine ⟨X,Y,?_⟩
  rw [dependence]
  exact mul_ne_zero (by norm_num) (p (σ.symm 3)).ne'
end Example

lemma assign {i j : Label} (h : i≠j) :
    ∃ σ : Equiv.Perm Label, σ.symm 0=i ∧ σ.symm 1=j := by
  let a : Equiv.Perm Label := Equiv.swap i 0
  let b : Equiv.Perm Label := Equiv.swap (a j) 1
  have z : a i=0 := Equiv.swap_apply_left _ _
  have p : 0≠a j := z ▸ a.injective.ne h
  refine ⟨a.trans b,?_,?_⟩
  · apply (a.trans b).symm_apply_eq.mpr
    rw [Equiv.trans_apply,z]
    exact (Equiv.swap_apply_of_ne_of_ne p (by decide : (0:Label)≠1)).symm
  apply (a.trans b).symm_apply_eq.mpr
  exact (Equiv.swap_apply_left _ _).symm

/-- In the completely separating case where the acceleration adds an
independent row, equality of some two masses is necessary and sufficient. -/
theorem mass_test {G : ℝ} (g : 0<G) (p : ∀ i,0<m i) :
    (∃ T q v u, Separate (fun i=>G*m i) (Ioi T) q v u ∧
      (∀ t∈Ioi T,Flat (q t)) ∧ ¬Plane (Ioi T) q ∧ Changes (fun i=>G*m i) u) ↔
      ∃ i j, i≠j ∧ m i=m j := by
  constructor
  · rintro ⟨T,q,v,u,s,f,h,a⟩
    obtain ⟨i,j,e,w⟩ := equal_masses s ((eventually_gt_atTop T).mono f) h a
    exact ⟨i,j,e,mul_left_cancel₀ g.ne' w⟩
  rintro ⟨i,j,d,e⟩
  obtain ⟨σ,b,c⟩ := assign d
  obtain ⟨T,q,v,s,_,w⟩ := Example.realize (fun i => mul_pos g (p i)) σ (by rw [b,c,e])
  exact ⟨T,q,v,_,s,w⟩

#print axioms mass_test

end Outbound
