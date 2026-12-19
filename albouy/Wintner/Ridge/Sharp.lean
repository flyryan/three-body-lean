module

public import Ridge.Assign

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


lemma nonzero (p : ∀ i,0<m i) (σ : Equiv.Perm Label) (i : Label) :
    level m (angle (B ∘ σ) Z) i≠0 := by
  let Y := angle (B ∘ σ) Z
  have h (i : Label) : Y i=0 ∨ Y i=1 := by
    change B (σ i) ⬝ᵥ Z=0 ∨ B (σ i) ⬝ᵥ Z=1
    generalize σ i=j
    fin_cases j <;> norm_num [B,Z,Matrix.vec3_dotProduct]
  have c : Y (σ.symm 0)=1 := by norm_num [Y,angle,B,Z,Matrix.vec3_dotProduct]
  have d : Y (σ.symm 2)=0 := by norm_num [Y,angle,B,Z,Matrix.vec3_dotProduct]
  have a : 0 < ∑ j,m j*Y j := by
    refine sum_pos' (fun j _=>mul_nonneg (p j).le ?_) ⟨_,mem_univ (σ.symm 0),?_⟩
    · rcases h j with t|t <;> rw [t];norm_num
    rw [c,mul_one]
    exact p _
  have b : (∑ j,m j*Y j)<∑ j,m j := by
    refine sum_lt_sum (fun j _=>?_) ⟨_,mem_univ (σ.symm 2),?_⟩
    · rcases h j with t|t <;> rw [t]
      · rw [mul_zero];exact (p j).le
      simp
    rw [d,mul_zero]
    exact p _
  have g := div_pos a (a.trans b)
  have k := (div_lt_one (a.trans b)).mpr b
  change Y i-_≠0
  rcases h i with t|t <;> rw [t] <;> linarith

lemma realize (p : ∀ i,0<m i) (σ : Equiv.Perm Label)
    (a : m (σ.symm 0)=m (σ.symm 1)) (w : m (σ.symm 2)=m (σ.symm 3))
    (r : m (σ.symm 0)≤m (σ.symm 2)) :
    ∃ T q v, Separate m (Ioi T) q v (U ∘ σ) ∧
      (∀ t∈Ioi T, Flat (q t)) ∧ ¬Plane (Ioi T) q ∧ Changes m (U ∘ σ) ∧
      ∀ i,¬Tendsto (altitude m q Z i) atTop (𝓝 0) := by
  have e : Apart (U ∘ σ) := fun i j h => distinct _ _ (σ.injective.ne h)
  obtain ⟨T,q,v,s,g⟩ := prescribe p e (B ∘ σ)
  refine ⟨T,q,v,s,?_,?_,?_,?_⟩
  · have d := s.symmetric g 0 (action_mass a w)
      (action_preserve.mpr paired.1) (action_preserve.mpr paired.2)
    intro t ht
    have k : Linked (action σ) Outbound.Example.X true ((q t ∘ σ.symm) ∘ σ) := by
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
  · exact change_labels (changes (fun i => p (σ.symm i)) a w r)
  intro i d
  exact nonzero p σ i (tendsto_nhds_unique
    (altitude_limit s g (fun i j => normal.2 (σ i) (σ j)) i) d)

end Shape

end Ridge
