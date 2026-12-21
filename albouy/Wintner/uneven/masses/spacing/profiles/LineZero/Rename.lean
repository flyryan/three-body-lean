module

public import LineZero.Orient

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open EqualStep Tilt Horizon Set Filter Topology LinePencil
variable {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ ν σ p δ : ℝ}

open LineCensus

lemma rebase (π : Order) (i j : Label) :
    axis (B ∘ π) (π.symm i) x j = axis B i x (π j) := by
  simp [axis]

lemma Turn.rename (k : Turn m I Q V₀ U B) (π : Order) :
    Turn (m ∘ π) I (fun t=>Q t ∘ π) (fun t=>V₀ t ∘ π) (U ∘ π) (B ∘ π) := by
  refine ⟨Oar.transfer π k.toSeparate,?_,?_,?_,?_⟩
  · intro i j
    rw [Oar.reorder]
    exact k.out (π i) j
  · filter_upwards [k.latePlane] with t ht
    obtain ⟨n,a,r⟩:=ht
    exact ⟨n,a,fun i j=>r (π i) (π j)⟩
  · rintro ⟨n,a,r⟩
    apply k.moving
    refine ⟨n,a,?_⟩
    intro t ht i j
    simpa using r t ht (π.symm i) (π.symm j)
  obtain ⟨i,x,y,z,α,γ,e⟩:=k.shear
  refine ⟨π.symm i,x,y,z,α,γ,fun j l=>e.line (π j) (π l),
    e.orthogonal,e.positive,?_,?_⟩
  · funext j
    simp only [Pi.smul_apply,rebase,e.along]
  · intro j l
    simp only [rebase]
    exact e.shear _ _


def undo (π : Order) (w : Picture) : Picture :=
  (w.1 ∘ π.symm,w.2 ∘ π.symm)

lemma restored {L : Finset Picture} (π : Order)
    (k : Covers L (U ∘ π) (B ∘ π)) :
    Covers (L.image (undo π)) U B := by
  obtain ⟨w,h,o,x,y,z,a,g,c,d,e,l,n,f,r⟩:=k
  have q (W : Row Label ℝ) (i : Label) (x : V ℝ) :
      axis (W ∘ π) o x (π.symm i)=axis W (π o) x i:=by simp [axis]
  refine ⟨_,Finset.mem_image_of_mem (undo π) h,π o,x,y,z,a,g,c,d,?_,l,n,?_,?_⟩
  · refine ⟨?_,e.orthogonal,e.positive,?_,?_⟩
    · intro i j
      simpa [Beam.angle] using e.line (π.symm i) (π.symm j)
    · funext i
      simpa only [Pi.smul_apply,q] using congrFun e.along (π.symm i)
    intro i j
    simpa only [q] using e.shear (π.symm i) (π.symm j)
  · intro i
    exact (q U i x).symm.trans (f _)
  intro i
  exact (q B i y).symm.trans (r _)

end LineZero
