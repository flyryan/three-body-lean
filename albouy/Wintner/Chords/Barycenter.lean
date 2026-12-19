module

public import Chords.History

/-! The fixed permutation is central inversion about the physical center of mass. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


variable [Fintype ι] {σ : Equiv.Perm ι} {X : Row ι ℝ}

def center (m : ι→ℝ) (X : Row ι ℝ) := (∑ i,m i)⁻¹ • ∑ i,m i • X i

def Central (σ : Equiv.Perm ι) (m : ι→ℝ) (X : Row ι ℝ) :=
  ∀ i, X (σ i)-center m X = -(X i-center m X)

theorem central_of_common (hm : ∀ i,0 < m i) (k : ∀ i,m (σ i)=m i)
    (g : ∃ z,∀ i,X (σ i)+X i=z) : Central σ m X := by
  obtain ⟨z,w⟩ := g
  intro i
  have nz : 0 < ∑ j,m j :=
    Finset.sum_pos (fun j _ => hm j) ⟨i,Finset.mem_univ i⟩
  have e : ∑ j,m j • X (σ j)=∑ j,m j • X j := by
    simpa only [k] using Equiv.sum_comp σ (fun j => m j • X j)
  have r : (∑ j,m j) • z = (∑ j,m j • X j)+(∑ j,m j • X j) := by
    rw [Finset.sum_smul]
    calc
      _ = ∑ j,m j • (X (σ j)+X j) := by simp only [w]
      _ = _ := by simp only [smul_add,Finset.sum_add_distrib,e]
  have d : z = center m X + center m X := by
    unfold center
    rw [← smul_add,←r,inv_smul_smul₀ nz.ne']
  rw [show X (σ i)=z-X i from eq_sub_of_add_eq (w i),d]
  abel

theorem Central.lengths (p : Central σ m X) (i j) :
    len (X (σ i)-X (σ j)) = len (X i-X j) := by
  have e : X (σ i)-X (σ j)= -(X i-X j) := by
    rw [←sub_sub_sub_cancel_right (X (σ i)) (X (σ j)) (center m X),p,p];abel
  rw [e,len,len,neg_dotProduct,dotProduct_neg,neg_neg]

theorem History.symmetry (r : History m I q v) (hm : ∀ i,0<m i) :
    ∃ σ : Equiv.Perm ι,σ≠1 ∧ Function.Involutive σ ∧ (∀ i,m (σ i)=m i) ∧
      ∀ t∈I,Central σ m (q t) ∧ Central σ m (v t) ∧
        ∀ i j,len (q t (σ i)-q t (σ j))=len (q t i-q t j) := by
  obtain ⟨a,b,c,x,y,p,h⟩ := r
  obtain ⟨σ,mv,inv,k,g⟩ := p.symmetry
  refine ⟨σ,fun e => mv (by rw [e];rfl),inv,k,fun t ht => ?_⟩
  have A := central_of_common hm k (g _ (h t ht).1)
  exact ⟨A,central_of_common hm k (g _ (h t ht).2),A.lengths⟩

end Chords
