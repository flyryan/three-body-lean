module

public import Horizon.Offsets

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

variable {σ : Equiv.Perm Label} {e : Bool} {c r : ℝ} {n : V ℝ} {b : Row Label ℝ}
variable {I : Set ℝ} {q v : ℝ → Row Label ℝ}

/-- A fixed isometry on relative positions and velocities, on the entire
original interval. No rate of approach to the velocity diagram is assumed. -/
theorem moving_plane (s : Separate m I q v u) (h : ∀ᶠ t in atTop,Flat (q t))
    (p : ¬Plane I q) (a : Changes m u) :
    ∃ σ e x, Choice σ e ∧ (∀ i,m (σ i)=m i) ∧ x ⬝ᵥ x=1 ∧
      ∀ t ∈ I, Linked σ x e (q t) ∧ Linked σ x e (v t) := by
  obtain ⟨b,l⟩ := s.constant
  obtain ⟨x,y,n,r,k,σ,e,w⟩ := s.arrangement l h p a
  have link := w.linked w.pattern
  obtain ⟨q',v',d⟩ := s.duo l h w.pattern.mass link
  exact ⟨σ,e,x,w.pattern.choice,w.pattern.mass,w.frame.fn,
    s.symmetric l 0 w.pattern.mass link (w.offsets d)⟩

theorem symmetry (s : Physical m I q v) (late : ∀ᶠ t in atTop,t∈I)
    (a : Apart u) (l : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (h : ∀ᶠ t in atTop,Flat (q t)) (p : ¬Plane I q) (j : Changes m u) :
    ∃ σ : Equiv.Perm Label, (∃ i,σ i≠i) ∧ (∀ i,m (σ i)=m i) ∧
      ∀ t∈I,∀ i k,len (q t (σ i)-q t (σ k))=len (q t i-q t k) := by
  obtain ⟨σ,e,x,j₁,j₂,_,j₃⟩ := moving_plane ⟨s,late,a,l⟩ h p j
  refine ⟨σ,j₁.moved,j₂,fun t ht i k=>?_⟩
  rw [(j₃ t ht).1 i k,move_length]

#print axioms moving_plane
#print axioms symmetry

end Horizon
