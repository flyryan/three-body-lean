module

public import Ridge.Lengths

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

open Outbound
namespace Shape


variable {σ : Equiv.Perm Label}

def action (σ : Equiv.Perm Label) := (σ.trans τ).trans σ.symm

lemma action_mass (a : m (σ.symm 0)=m (σ.symm 1)) (b : m (σ.symm 2)=m (σ.symm 3)) :
    ∀ i,m (action σ i)=m i := by
  have f (i) : m (σ.symm (τ i))=m (σ.symm i) := by
    fin_cases i
    · exact a.symm
    · exact a
    · exact b.symm
    exact b
  intro i
  rw [action,Equiv.trans_apply,Equiv.trans_apply,f,Equiv.symm_apply_apply]

lemma action_preserve :
    Linked (action σ) Outbound.Example.X true (u ∘ σ) ↔
      Linked τ Outbound.Example.X true u := by
  simp only [Linked,action,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  constructor
  · intro h i j
    simpa using h (σ.symm i) (σ.symm j)
  exact fun h i j=>h _ _

lemma ordered {i j k l : Label} (h : All i j k l) (e : m i=m j) (f : m k=m l)
    (d : m i≤m k) :
    ∃ σ : Equiv.Perm Label, m (σ.symm 0)=m (σ.symm 1) ∧
      m (σ.symm 2)=m (σ.symm 3) ∧ m (σ.symm 0)≤m (σ.symm 2) := by
  obtain ⟨σ,a,b⟩ := Outbound.assign h.ij
  have t (r : Label) (e : r≠0) (p : r≠1) : m (σ.symm r)=m k := by
    rcases h.cases (σ.symm r) with r'|r'|r'|r'
    · exact (e (σ.symm.injective (r'.trans a.symm))).elim
    · exact (p (σ.symm.injective (r'.trans b.symm))).elim
    · rw [r']
    rw [r',f]
  refine ⟨σ,by rw [a,b,e],?_,?_⟩
  · rw [t 2 (by decide) (by decide),t 3 (by decide) (by decide)]
  rw [a,t 2 (by decide) (by decide)]
  exact d

lemma assign {i j k l : Label} (h : All i j k l) (e : m i=m j) (f : m k=m l) :
    ∃ σ : Equiv.Perm Label, m (σ.symm 0)=m (σ.symm 1) ∧
      m (σ.symm 2)=m (σ.symm 3) ∧ m (σ.symm 0)≤m (σ.symm 2) := by
  rcases le_total (m i) (m k) with a|a
  · exact ordered h e f a
  exact ordered ⟨h.kl,h.ik.symm,h.jk.symm,h.il.symm,h.jl.symm,h.ij⟩ f e a

end Shape

end Ridge
