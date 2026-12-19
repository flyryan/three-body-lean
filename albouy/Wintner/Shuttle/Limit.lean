module

public import Shuttle.Eliminate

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

lemma dynamic {G : ℝ} (hG : 0<G) (p : Wake.Deck (fun i=>G*m i) u b L x y z k a)
    (s : Separate (fun i=>G*m i) I q v u) (l : Gives (fun i=>G*m i) q u b)
    (w : Warp (fun i=>G*m i) (site (fun i=>G*m i) u y) τ o)
    (j : Linked τ x o b) : Oar.Symmetry m I q v := by
  have c := s.symmetric l 0 w.same (motion p w) j
  refine ⟨τ,w.turn.moved,w.turn.twice,fun i=>mul_left_cancel₀ hG.ne' (w.same i),
    .inr ⟨x,o,p.norm,c⟩,?_⟩
  intro t h i j
  constructor
  · rw [(c t h).1 i j,move_length]
  rw [(c t h).2 i j,move_length]

theorem narrow {G : ℝ} (hG : 0<G)
    (p : Wake.Deck (fun i=>G*m i) u b L x y z k a)
    (s : Separate (fun i=>G*m i) I q v u)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (l : Gives (fun i=>G*m i) q u b)
    (t : ¬Chords.LocalAffine I q) (g : ¬Oar.Symmetry m I q v) :
    resolves (fun i=>G*m i) u L x := by
  obtain ⟨_,τ,o,r,u₁,f,h⟩ := still p s l e t
  have w : Warp (fun i=>G*m i) (site (fun i=>G*m i) u y) τ o := ⟨r,u₁,f,h⟩
  obtain ⟨_,_,d⟩ := pair p w s l e
  by_contra i
  exact g (dynamic hG p s l w (nonaffine p w d i))

end Shuttle
