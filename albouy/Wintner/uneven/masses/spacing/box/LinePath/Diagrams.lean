module

public import LinePath.Branches

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Polynomial
variable {n k m : ℕ} {flat : Prop} {d : Seed ℝ}

namespace Everywhere
variable {F G : ℝ→ℝ}

lemma const (c : ℝ) (n : ℕ) : Everywhere n (fun _=>c) :=
  ⟨C c,by simp,fun _=>by simp⟩

lemma along : Everywhere 1 (fun t=>t) :=
  ⟨X,by simp,fun _=>by simp⟩

lemma plus (p : Everywhere n F) (q : Everywhere n G) :
    Everywhere n (fun t=>F t+G t) := by
  obtain ⟨f,hf,f'⟩:=p
  obtain ⟨g,hg,g'⟩:=q
  exact ⟨f+g,(natDegree_add_le f g).trans (max_le hf hg),
    fun t=>by simp only [eval_add,f',g']⟩

lemma minus (p : Everywhere n F) (q : Everywhere n G) :
    Everywhere n (fun t=>F t-G t) := by
  obtain ⟨f,hf,f'⟩:=p
  obtain ⟨g,hg,g'⟩:=q
  exact ⟨f-g,(natDegree_sub_le f g).trans (max_le hf hg),
    fun t=>by simp only [eval_sub,f',g']⟩

lemma times (p : Everywhere n F) (q : Everywhere m G) :
    Everywhere (n+m) (fun t=>F t*G t) := by
  obtain ⟨f,hf,f'⟩:=p
  obtain ⟨g,hg,g'⟩:=q
  exact ⟨f*g,natDegree_mul_le.trans (Nat.add_le_add hf hg),fun t=>by simp only [eval_mul,f',g']⟩

lemma byConst (p : Everywhere n F) (c : ℝ) :
    Everywhere n (fun t=>c*F t) := by
  simpa only [zero_add] using (const c 0).times p

lemma over (p : Everywhere n F) (c : ℝ) :
    Everywhere n (fun t=>F t/c) := by
  simpa only [div_eq_mul_inv,mul_comm] using p.byConst c⁻¹

lemma opp (p : Everywhere n F) : Everywhere n (fun t=> -F t) := by
  simpa only [neg_one_mul] using p.byConst (-1)

lemma total {V : ℝ→Vec ℝ} (p : ∀ i, Everywhere n (fun t=>V t i)) :
    Everywhere n (fun t=>∑ i,V t i) := by
  simp only [Fin.sum_univ_four]
  exact (((p 0).plus (p 1)).plus (p 2)).plus (p 3)
end Everywhere

/-- Vary the direction (0, 0, 1, t) while keeping the limiting sites fixed. -/
def Fan (n : ℕ) (F : ℝ→Vec ℝ) := ∀ i, Everywhere n (fun t=>F t i)

namespace Fan
variable {F G : ℝ→Vec ℝ}

lemma difference (f : Fan n F) (i j : Label) :
    Everywhere n (fun t=>F t j-F t i) := (f j).minus (f i)

lemma direction : Fan 1 (EqualStep.shape (1:ℝ)) := by
  intro i
  fin_cases i
  · exact Everywhere.const 0 1
  · exact Everywhere.const 0 1
  · exact Everywhere.const 1 1
  · exact Everywhere.along

lemma force (f : Fan n F) (μ X : Vec ℝ) : Fan n (fun t=>gravity μ X (F t)) := by
  have r (i : Label) : Everywhere n (fun t=>accel μ (baseEdges X) (F t) i) :=
    Everywhere.total (V:=fun t j=>μ j*baseEdges X i j*(F t j-F t i))
      (fun j=>(f.difference i j).byConst _)
  exact fun i=>(r i).minus (r 0)

lemma shift (f : Fan n F) (μ X : Vec ℝ) (l : ℝ) :
    Fan n (fun t=>tangent (F t) (gravity μ X) l) :=
  fun i=>(f.force μ X i).plus ((f i).byConst l)

lemma shear (f : Fan n F) (g : Fan m G) (μ X : Vec ℝ) :
    Fan (n+m) (fun t=>pair μ X (F t) (G t)) := by
  have r (i : Label) : Everywhere (n+m) (fun t=>accel μ (LineGuard.tilt X (F t)) (G t) i) :=
    Everywhere.total (V:=fun t j=>μ j*LineGuard.tilt X (F t) i j*(G t j-G t i))
      (fun j=>((((f.difference i j).over _).byConst _).byConst _).times (g.difference i j))
  exact fun i=>(r i).minus (r 0)

lemma volume (f : Fan n F) (g : Fan m G) (X : Vec ℝ) :
    Everywhere (n+m) (fun t=>bracket X (F t) (G t)) := by
  have r (i j k : Label) := (((f.difference 0 j).times (g.difference 0 k)).minus
    ((f.difference 0 k).times (g.difference 0 j))).byConst (X i-X 0)
  simp only [bracket_eq]
  exact ((r 1 2 3).plus (r 2 3 1)).plus (r 3 1 2)
end Fan

end LinePath
