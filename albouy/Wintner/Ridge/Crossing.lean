module

public import Ridge.Axis
public import Horizon.History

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

theorem crossing (s : Separate m I q v u) (h : ∀ᶠ t in atTop,Flat (q t))
    (p : ¬Plane I q) (a : Changes m u) :
    ∃ σ e x, Choice σ e ∧ (∀ i,m (σ i)=m i) ∧ x ⬝ᵥ x=1 ∧
      (∀ t ∈ I, Linked σ x e (q t) ∧ Linked σ x e (v t)) ∧
      (e=false → ∃ l o,l≠o ∧ σ l=l ∧ σ o=o ∧
        ∀ z : V ℝ,(∀ i j,(u i-u j) ⬝ᵥ z=0) →
          ∀ t∈I,altitude m q z l t=0 ∧ altitude m q z o t=0 ∧
            altitude m v z l t=0 ∧ altitude m v z o t=0) := by
  obtain ⟨b,r⟩ := s.constant
  obtain ⟨x,y,n,d,k,σ,e,w⟩ := s.arrangement r h p a
  have link := w.linked w.pattern
  obtain ⟨_,_,d'⟩ := s.duo r h w.pattern.mass link
  have f := s.symmetric r 0 w.pattern.mass link (w.offsets d')
  refine ⟨σ,e,x,w.pattern.choice,w.pattern.mass,w.frame.fn,f,?_⟩
  rintro rfl
  obtain ⟨i,j,l,o,g,c|c⟩ := w.pattern.choice
  · have t : σ l=l := c.1 ▸ Equiv.swap_apply_of_ne_of_ne g.ik.symm g.jk.symm
    have v' : σ o=o := c.1 ▸ Equiv.swap_apply_of_ne_of_ne g.il.symm g.jl.symm
    refine ⟨l,o,g.kl,t,v',?_⟩
    intro z hz a ha
    have e := pivot link t v' (s.away l o g.kl) (hz l o)
    obtain ⟨q',v''⟩ := f a ha
    exact ⟨through e s.run.mass w.pattern.mass q' t,through e s.run.mass w.pattern.mass q' v',
      through e s.run.mass w.pattern.mass v'' t,through e s.run.mass w.pattern.mass v'' v'⟩
  cases c.2

theorem two_pairs (s : Separate m I q v u) (h : ∀ᶠ t in atTop,Flat (q t))
    (p : ¬Plane I q) (a : Changes m u) (e : ∀ i j,(u i-u j) ⬝ᵥ z=0)
    (d : ∀ i,¬Tendsto (altitude m q z i) atTop (𝓝 0)) :
    ∃ i j k l,All i j k l ∧ m i=m j ∧ m k=m l ∧ ∃ x : V ℝ,x ⬝ᵥ x=1 ∧
      ∀ t∈I,Linked (Four.opposite i k j l) x true (q t) ∧ Linked (Four.opposite i k j l) x true (v t) := by
  obtain ⟨σ,b,x,c,w,v',f,t⟩ := crossing s h p a
  have u' : b≠false := by
    intro g
    obtain ⟨i,_,_,_,_,r⟩ := t g
    exact d i (tendsto_const_nhds.congr' (s.late.mono fun a ha => (r z e a ha).1.symm))
  obtain ⟨i,j,k,l,g,h'|h'⟩ := c
  · exact (u' h'.2).elim
  obtain ⟨rfl,rfl⟩ := h'
  refine ⟨i,j,k,l,g,?_,?_,x,v',f⟩
  · rw [←g.mid.values.1,w]
  rw [←g.mid.values.2.1,w]

end Ridge
