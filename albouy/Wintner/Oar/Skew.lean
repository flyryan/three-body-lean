module

public import Oar.Resolve
public import Beam.Motion

@[expose] public section
noncomputable section
namespace Oar
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a c : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {o : ι}

/-- A force difference and a velocity difference violate reciprocity on
the limiting diagram. This tests only masses and the limiting velocities. -/
def Skew (m : ι → ℝ) (u : Row ι ℝ) :=
  ∃ i j i' j', (u i-u j) ⬝ᵥ (force m u i'-force m u j') ≠
    (u i'-u j') ⬝ᵥ (force m u i-force m u j)

lemma Skew.independent (h : Skew m u) : Independent m u := by
  rintro ⟨d,r⟩
  obtain ⟨i,j,i',j',a⟩ := h
  exact a (by rw [r,r,dotProduct_smul,dotProduct_smul,dotProduct_comm])

lemma Skew.oblique (h : Skew m u) : ¬Principal m u q := by
  rintro ⟨x,y,z,a,k,_,p,b,_,_,_,_,_,_,A,B⟩
  obtain ⟨i,j,i',j',v⟩ := h
  apply v
  rw [split_dot b (p i j),split_dot b (p i' j')]
  simp only [sub_dotProduct]
  unfold angle at A B
  rw [A,A,B,B]
  ring

theorem compact {G : ℝ} (N : 3 < Fintype.card ι) (hG : 0<G)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (n : ¬breakUp (fun i=>G*m i) u)
    (w : Skew (fun i=>G*m i) u) : Chords.History m I q v := by
  by_cases r : Straight u
  · exact Beam.classification N hG s e np r w.independent
  exact Oar.classification N hG s e np r n w.oblique

end Oar
