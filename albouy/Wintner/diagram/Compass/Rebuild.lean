module

public import Compass.Factor

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
variable {A B : Table ℝ}

lemma gram_exact (h : ∀ i j,gram A i j=gram B i j)
    (ha : ∀ i,A i i=0) (hb : ∀ i,B i i=0)
    (a : ∀ i j,A i j=A j i) (b : ∀ i j,B i j=B j i) : A=B := by
  have z (i : Idx) : A i.succ 0=B i.succ 0 := by
    have w:=h i i
    rw [gram,gram,Matrix.of_apply,Matrix.of_apply,ha,hb] at w
    linarith
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [ha,hb]
  · rw [a,b,z]
  · exact z _
  rename_i i j
  have w:=h i j
  rw [gram,gram,Matrix.of_apply,Matrix.of_apply,z,z] at w
  linarith

/-- The minor test is exact for *raw* squared distances. The four points
may coincide or be collinear. -/
theorem fits_iff : Fits A ↔ ∃ u : Row Label ℝ, Flat u ∧ edge u=A := by
  constructor
  · rintro ⟨d,s,r,f,z⟩
    have b (i j : Idx) : gram A i j=gram A j i := by
      simp only [gram,Matrix.of_apply]
      rw [s i.succ j.succ,add_comm]
    obtain ⟨x,y,a⟩:=two_columns z b r f
    let u : Row Label ℝ:=Fin.cases 0 fun i=>![x i,y i,0]
    have v (i : Idx) : u i.succ-u 0=![x i,y i,0] := by simp [u]
    have m (i j : Idx) : gram (edge u) i j=gram A i j := by
      rw [gram_dot,v,v,a]
      simp
    have e :=gram_exact m (fun i=>by rw [edge,sub_self,zero_dotProduct]) d
      (fun i j=>by rw [edge,edge,←len_sq,←len_sq,len_sub]) s
    exact ⟨u,flat_gram.mpr (by rw [e,z]),e⟩
  rintro ⟨u,f,rfl⟩
  exact fits f

end Compass
