module

public import Compass.Repeat

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- Mass- and speed-preserving permutation. Its order is unrestricted. -/
def Permutes (m : Label → ℝ) (u : Row Label ℝ) : Prop :=
  ∃ σ : Equiv.Perm Label, (∃ i,σ i≠i) ∧ (∀ i,m (σ i)=m i) ∧
    ∀ i j,len (u (σ i)-u (σ j))=len (u i-u j)

lemma orbit {σ : Equiv.Perm Label} (a : All i j k l) (s : σ i=j) (t : σ j=k) :
    σ k=i ∧ σ l=l ∨ σ k=l ∧ σ l=i := by
  have w (r : Label) (b : r≠i) (c : r≠j) : σ r=i ∨ σ r=l := by
    rcases a.cases (σ r) with e|e|e|e
    · exact .inl e
    · exact (b (σ.injective (e.trans s.symm))).elim
    · exact (c (σ.injective (e.trans t.symm))).elim
    exact .inr e
  have f := w l a.il.symm a.jl.symm
  rcases w k a.ik.symm a.jk.symm with h|h
  · exact .inl ⟨h,f.resolve_left fun b=>a.kl (σ.injective (h.trans b.symm))⟩
  exact .inr ⟨h,f.resolve_right fun b=>a.kl (σ.injective (h.trans b.symm))⟩

theorem unordered (d : Four.Apart u) :
    Pass m u ↔ Flat u ∧ Permutes m u := by
  constructor
  · rintro ⟨f,σ,⟨i,w⟩,_,a,b⟩
    exact ⟨f,σ,⟨i,fun h=>w (congrArg u h)⟩,a,fun i j=>edge_match.mp (b i j)⟩
  rintro ⟨f,σ,⟨r,h⟩,p,w⟩
  have b (i j : Label) :=edge_match.mpr (w i j)
  by_cases o : Function.Involutive σ
  · exact ⟨f,σ,⟨r,d _ _ h⟩,o,p,b⟩
  obtain ⟨i,v⟩:=not_forall.mp o
  generalize s : σ i=j at v
  generalize t : σ j=k at v
  change k≠i at v
  have ij : i≠j := fun e=>v (t.symm.trans ((congrArg σ e.symm).trans (s.trans e.symm)))
  have jk : j≠k := by intro e;exact ij (σ.injective (s.trans (e.trans t.symm)))
  obtain ⟨l,a⟩:=All.complete ij v.symm jk
  rcases orbit a s t with ⟨x,y⟩|⟨x,y⟩
  · have e : m i=m j := by rw [←s,p]
    have u₁:=b j k
    have u₃:=b i l
    rw [t,x,edge_comm _ k i] at u₁
    rw [s,y] at u₃
    refine ⟨f,Equiv.swap i j,⟨i,?_⟩,Equiv.swap_apply_self _ _,?_,?_⟩
    · rw [Equiv.swap_apply_left];exact d _ _ ij.symm
    · intro o
      by_cases g : o=i
      · rw [g,Equiv.swap_apply_left,e]
      by_cases b : o=j
      · rw [b,Equiv.swap_apply_right,e]
      rw [Equiv.swap_apply_of_ne_of_ne g b]
    exact swap_edges a.roll.roll u₁ u₃.symm
  refine ⟨f,σ*σ,⟨i,?_⟩,?_,?_,?_⟩
  · rw [Equiv.Perm.mul_apply,s,t];exact d _ _ v
  · intro r
    rcases a.cases r with e|e|e|e <;> rw [e] <;> simp only [Equiv.Perm.mul_apply,s,t,x,y]
  · intro r;rw [Equiv.Perm.mul_apply,p,p]
  intro u v
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,b,b]

end Compass
