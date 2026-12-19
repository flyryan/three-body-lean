module

public import Outbound.Example

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
variable {m : Label → ℝ} {u b : Row Label ℝ} {q v : ℝ → Row Label ℝ}
  {a t : ℝ} {I : Set ℝ} {n : V ℝ}

namespace Example


lemma normal (w : V ℝ) : ∃ n : V ℝ,n≠0 ∧ X ⬝ᵥ n=0 ∧ w ⬝ᵥ n=0 := by
  by_cases h : w 1=0
  · refine ⟨Y,fun l=>?_,?_,?_⟩
    · have a := congrFun l 1
      norm_num [Y] at a
    · norm_num [X,Y,Matrix.vec3_dotProduct]
    norm_num [Y,Matrix.vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
    exact h
  refine ⟨![0,-w 2,w 1],fun l=>h (congrFun l 2),?_,?_⟩
  · norm_num [X,Matrix.vec3_dotProduct]
  simp [Matrix.vecHead,Matrix.vecTail]
  ring

lemma flat (p : Linked τ X false u) : Flat u := by
  obtain ⟨n,t,h,g⟩ := normal (u 0-u 2)
  have t₀ (i : Label) :
      (u i-u 2) ⬝ᵥ n= -((u (τ i)-u 2) ⬝ᵥ n) := by
    rw [p i 2,collective h,show τ 2=2 from rfl,polarity]
    simp
  have d (i : Label) : (u i-u 2) ⬝ᵥ n=0 := by
    fin_cases i
    · exact g
    · change (u 1-u 2) ⬝ᵥ n=0
      rw [t₀ 1,show τ 1=0 from rfl,g,neg_zero]
    · change (u 2-u 2) ⬝ᵥ n=0
      rw [sub_self,zero_dotProduct]
    have r := t₀ 3
    rw [show τ 3=3 from rfl] at r
    change (u 3-u 2) ⬝ᵥ n=0
    linarith
  refine ⟨n,t,fun i j=>?_⟩
  rw [←sub_sub_sub_cancel_right (u i) (u j) (u 2),sub_dotProduct,d,d,sub_self]

def action (σ : Equiv.Perm Label) := (σ.trans τ).trans σ.symm

lemma action_mass {σ : Equiv.Perm Label} (h : m (σ.symm 0)=m (σ.symm 1)) :
    ∀ i,m (action σ i)=m i := by
  have f (i) : m (σ.symm (τ i))=m (σ.symm i) := by
    fin_cases i
    · exact h.symm
    · exact h
    · rfl
    rfl
  intro i
  rw [action,Equiv.trans_apply,Equiv.trans_apply,f,Equiv.symm_apply_apply]

lemma action_preserve {σ : Equiv.Perm Label} {u : Row Label ℝ} :
    Linked (action σ) X false (u ∘ σ) ↔ Linked τ X false u := by
  simp only [Linked,action,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  constructor
  · intro h i j
    simpa using h (σ.symm i) (σ.symm j)
  exact fun h i j=>h _ _
end Example

end Outbound
