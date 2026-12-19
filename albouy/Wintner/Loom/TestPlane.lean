module

public import Loom.Velocities

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {i j i' j' : Label} {P : Label→Label→ℝ}
  {L : Grid Label}

variable {u b : Row Label ℝ} {x y z : V ℝ} {k a d : ℝ} {h : Profile}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}

lemma refinement (s : Separate m I q v u)
    (r : ¬Straight u) (o : Label)
    (t : Oar.Principal m u q) (d : Independent m u) :
    ∃ (b : Row Label ℝ) (L : Grid Label) (x y z : V ℝ) (k a : ℝ),
      Wake.Deck m u b L x y z k a ∧ Gives m q u b := by
  obtain ⟨x,y,z,a,k,n,c,g,u₀,_,b₁,b₂,_,l,j,h⟩ := t
  obtain ⟨b,hb⟩ := s.constant
  have t : aligned u b y z := fun i j => tendsto_nhds_unique (Sail.limiting hb c i j) (l i j)
  obtain ⟨i,k₁,t₁⟩ := Sail.pivot r g c o
  obtain ⟨f₁,f₂⟩ := Beam.own t₁
  exact ⟨b,Beam.frame t₁,x,y,z,k,a,
    ⟨s.run.mass,s.away,g,c,f₁,f₂,t₁,j,h,t,u₀,b₁,b₂,n,apart_axes g c j h d⟩,hb⟩

theorem first_case {G : ℝ} (hG : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (d : Independent (fun i=>G*m i) u)
    (f : ¬Oar.Symmetry m I q v) : Pattern m u := by
  have N : 3<Fintype.card Label := by decide
  by_cases t : Oar.Exceptional (fun i=>G*m i) q u
  · rcases t with r|⟨r,t⟩
    · exact (r.2 d).elim
    have c : ¬Chords.LocalAffine I q := by
      intro w
      apply f
      obtain ⟨τ,z,a,b,c⟩ := ((Chords.local_iff s.run hG N np).mp w).symmetry hm
      refine ⟨τ,?_,a,b,.inl (fun t h=>⟨(c t h).1,(c t h).2.1⟩),
        fun t h i j=>⟨(c t h).2.2 i j,(c t h).2.1.lengths i j⟩⟩
      by_contra! t
      exact z (Equiv.ext t)
    obtain ⟨_,_,_,_,_,_,_,p,h⟩ := refinement s r 0 t d
    obtain ⟨σ,e,x,z,h,b,r⟩ := from_limit p s h e c
    exact ⟨σ,e,x,z,fun i=>mul_left_cancel₀ hG.ne' (h i),b,r⟩
  exact (f (Oar.symmetry N hG hm s e np t)).elim

end Loom
