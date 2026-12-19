module

public import Shuttle.Limit

@[expose] public section
noncomputable section
namespace Shuttle
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {i j i' j' : Label} {P : Label→Label→ℝ}
  {L : Grid Label}

variable {u b : Row Label ℝ} {x y z : V ℝ} {k a d : ℝ} {h : Profile}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}

variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}

structure Special (m : Label→ℝ) (u b : Row Label ℝ) (L : Grid Label)
    (x y z : V ℝ) (k a : ℝ) (τ : Equiv.Perm Label) (o : Bool) : Prop where
  deck : Wake.Deck m u b L x y z k a
  quiet : Quiet m u y
  warp : Warp m (site m u y) τ o
  fit : resolves m u L x
  stray : ¬L.Holds (angle b x)
  inside : L.Holds (angle b y)

theorem special {G : ℝ} (hG : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (d : Independent (fun i=>G*m i) u)
    (f : ¬Oar.Symmetry m I q v) :
    ∃ b L x y z k a τ o, Special (fun i=>G*m i) u b L x y z k a τ o ∧
      Gives (fun i=>G*m i) q u b := by
  have N : 3<Fintype.card Label := by decide
  have t : Oar.Exceptional (fun i=>G*m i) q u :=
    by_contra fun c=>f (Oar.symmetry N hG hm s e np c)
  obtain ⟨r,t⟩ := t.resolve_left fun w=>w.2 d
  have c : ¬Chords.LocalAffine I q := by
    intro w
    apply f
    obtain ⟨τ,z,a,b,c⟩ := ((Chords.local_iff s.run hG N np).mp w).symmetry hm
    refine ⟨τ,?_,a,b,.inl (fun t h=>⟨(c t h).1,(c t h).2.1⟩),
      fun t h i j=>⟨(c t h).2.2 i j,(c t h).2.1.lengths i j⟩⟩
    by_contra! t
    exact z (Equiv.ext t)
  obtain ⟨b,L,x,y,z,k,a,p,l⟩ := refinement s r 0 t d
  obtain ⟨h,τ,o,r,j,t,w⟩ := still p s l e c
  have f₁ := narrow hG p s e l c f
  have f₂ := fit_y p h
  refine ⟨b,L,x,y,z,k,a,τ,o,⟨p,h,⟨r,j,t,w⟩,f₁,?_,p.intercept s l e p.tilt f₁ f₂⟩,l⟩
  intro v
  apply c
  apply Loom.erase p s l e f₁
  have H : angle (L.res b) x=0 := funext fun i=>(L.drop b i x).trans (v i)
  rw [H]
  intro i
  simp [Grid.err]

end Shuttle
