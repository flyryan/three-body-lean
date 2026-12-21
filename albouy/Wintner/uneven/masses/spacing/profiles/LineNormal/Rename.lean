module

public import LineNormal.Eight
public import LinePencil.Unpaired

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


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
  obtain ⟨β,⟨i,x,y,z,α,γ,e⟩,g⟩:=k.shear
  refine ⟨β,⟨π.symm i,x,y,z,α,γ,fun j l=>e.line (π j) (π l),
    e.orthogonal,e.positive,?_,?_⟩,g⟩
  · funext j
    simp only [Pi.smul_apply,rebase,e.along]
  · intro j l
    simp only [rebase]
    exact e.shear _ _

def undo (π : Order) (w : PathPair) : PathPair :=
  (fun t=>w.1 t ∘ π.symm,fun t=>w.2 t ∘ π.symm)

lemma restored {L : Finset PathPair} (π : Order)
    (k : Covers L (fun t=>Q t ∘ π) (fun t=>V₀ t ∘ π)) :
    Covers (L.image (undo π)) Q V₀ := by
  obtain ⟨w,h,S,r⟩:=k
  refine ⟨_,Finset.mem_image_of_mem (undo π) h,S,?_⟩
  filter_upwards [r] with t g
  constructor
  · funext i
    simpa [Shift.posAt,Shift.send,undo] using congrFun g.1 (π.symm i)
  · funext i
    simpa [Shift.velAt,Shift.send,undo] using congrFun g.2 (π.symm i)

end LineNormal
