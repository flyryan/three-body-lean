module

public import Horizon.Match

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

def Changes (m : Label → ℝ) (u : Row Label ℝ) :=
  ∃ x y,tri (row u x) (row u y) (row (force m u) x)≠0

structure Arrangement (m : Label → ℝ) (u b : Row Label ℝ) (x y n : V ℝ) (r k : ℝ)
    (σ : Equiv.Perm Label) (e : Bool) : Prop extends Compass m u b x y n r k where
  pattern : Pattern m (row u x) (row u y) (row (force m u) x-k • row u x) σ e

theorem Separate.arrangement (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop,Flat (q t)) (p : ¬Plane I q) (d : Changes m u) :
    ∃ x y n r k σ e, Arrangement m u b x y n r k σ e := by
  obtain ⟨_,_,g⟩ := d
  obtain ⟨x,y,n,r,k,f⟩ := s.compass l p h g
  obtain ⟨σ,e,t⟩ := (f.marks s.run.mass s.away).select
  exact ⟨x,y,n,r,k,σ,e,f,t⟩

/-- This part concerns the asymptotic velocities alone. -/
theorem velocity_symmetry (s : Separate m I q v u) (h : ∀ᶠ t in atTop, Flat (q t))
    (p : ¬Plane I q) (d : Changes m u) :
    ∃ σ e x, Choice σ e ∧ (∀ i,m (σ i)=m i) ∧ x ⬝ᵥ x=1 ∧ Linked σ x e u := by
  obtain ⟨b,l⟩ := s.constant
  obtain ⟨x,y,n,r,k,σ,e,w⟩ := s.arrangement l h p d
  exact ⟨σ,e,x,w.pattern.choice,w.pattern.mass,w.frame.fn,w.linked w.pattern⟩

theorem equal_masses (s : Separate m I q v u) (h : ∀ᶠ t in atTop, Flat (q t))
    (p : ¬Plane I q) (d : Changes m u) : ∃ i j, i≠j ∧ m i=m j := by
  obtain ⟨_,_,_,w,t,_⟩ := velocity_symmetry s h p d
  obtain ⟨i,g⟩ := w.moved
  exact ⟨_,i,g,t i⟩

#print axioms velocity_symmetry
#print axioms equal_masses

end Horizon
