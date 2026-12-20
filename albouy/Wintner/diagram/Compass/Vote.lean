module

public import Compass.Nine
public import Compass.Rebuild

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
def Preserves {K : Type} [Zero K] (m : Label → K) (D : Table K) (f : Label → Label) :=
  (∃ i,D (f i) i≠0) ∧ (∀ i,m (f i)=m i) ∧ ∀ i j,D (f i) (f j)=D i j

def Accept {K : Type} [Field K] [LE K] (m : Label → K) (D : Table K) : Prop :=
  Fits D ∧ ∃ f ∈ nine, Preserves m D f

theorem diagram_iff : Pass m u ↔ Accept m (edge u) := by
  constructor
  · rintro ⟨p,σ,⟨i,t⟩,h,a,b⟩
    exact ⟨fits p,σ,(nine_iff _).mpr ⟨h,i,fun e=>t (congrArg u e)⟩,
      ⟨i,mt edge_eq_zero.mp t⟩,a,b⟩
  rintro ⟨⟨_,_,_,_,w⟩,f,r,⟨i,t⟩,a,b⟩
  have h:=(nine_iff f).mp r
  let e : Equiv.Perm Label:=⟨f,f,h.1,h.1⟩
  exact ⟨flat_gram.mpr w,e,⟨i,mt edge_eq_zero.mpr t⟩,h.1,a,b⟩

theorem raw {A : Table ℝ} :
    Accept m A ↔ ∃ u : Row Label ℝ, edge u=A ∧ Pass m u := by
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩:=fits_iff.mp h.1
    exact ⟨u,rfl,diagram_iff.mpr h⟩
  rintro ⟨u,rfl,h⟩
  exact diagram_iff.mp h

end Compass
