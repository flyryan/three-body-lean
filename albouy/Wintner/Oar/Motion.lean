module

public import Oar.Turn
public import Oar.Reciprocal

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

/-- All the exceptions left by the force tests are cases of a symmetric
linear law. In rank one the law is central. In rank two its principal
directions are fixed by the normal displacement. -/
def Exceptional (m : ι → ℝ) (q : ℝ → Row ι ℝ) (u : Row ι ℝ) :=
  (Straight u ∧ ¬Independent m u) ∨ (¬Straight u ∧ Principal m u q)

theorem alternative {G : ℝ} (N : 3 < Fintype.card ι) (hG : 0<G)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (ne : ¬Exceptional (fun i=>G*m i) q u) :
    Chords.History m I q v ∨ Directional m I q v := by
  by_cases w : breakUp (fun i=>G*m i) u
  · exact .inr (turn N hG s e np w)
  left
  by_cases r : Straight u
  · exact Beam.classification N hG s e np r (by_contra fun a=>ne (.inl ⟨r,a⟩))
  exact Oar.classification N hG s e np r w (fun d=>ne (.inr ⟨r,d⟩))

def Symmetry (m : ι → ℝ) (I : Set ℝ) (q v : ℝ → Row ι ℝ) :=
  ∃ τ : Equiv.Perm ι, (∃ i,τ i≠i) ∧ Function.Involutive τ ∧ (∀ i,m (τ i)=m i) ∧
    ((∀ t∈I,Chords.Central τ m (q t) ∧ Chords.Central τ m (v t)) ∨
      ∃ (x : V ℝ) (e : Bool),x ⬝ᵥ x=1 ∧ ∀ t∈I,Linked τ x e (q t) ∧ Linked τ x e (v t)) ∧
    ∀ t∈I,∀ i j,len (q t (τ i)-q t (τ j))=len (q t i-q t j) ∧
      len (v t (τ i)-v t (τ j))=len (v t i-v t j)

theorem symmetry {G : ℝ} (N : 3 < Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (ne : ¬Exceptional (fun i=>G*m i) q u) :
    Symmetry m I q v := by
  rcases alternative N hG s e np ne with f|⟨τ,x,d,n,hi,a,b,c⟩
  · obtain ⟨τ,z,a,b,c⟩ := f.symmetry hm
    refine ⟨τ,?_,a,b,.inl (fun t h=>⟨(c t h).1,(c t h).2.1⟩),
      fun t h i j=>⟨(c t h).2.2 i j,(c t h).2.1.lengths i j⟩⟩
    by_contra! t
    exact z (Equiv.ext t)
  refine ⟨τ,hi,a,b,.inr ⟨x,d,n,c⟩,?_⟩
  intro t h i j
  constructor
  · rw [(c t h).1 i j,move_length]
  · rw [(c t h).2 i j,move_length]

lemma Skew.excludes (w : Skew m u) : ¬Exceptional m q u :=
  fun g=>g.elim (fun z=>z.2 w.independent) (fun z=>w.oblique z.2)

theorem moving_plane [DecidableEq ι] {G : ℝ}
    (N : 3 < Fintype.card ι) (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I,Apart (q t))
    (dq : ∀ t∈I,HasDerivAt q (v t) t)
    (dv : ∀ t∈I,∀ i,HasDerivAt (fun r=>v r i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j-q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I) (distinct : Apart u)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (flat : ∀ᶠ t in atTop,∃ n : V ℝ,n ≠ 0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ n=0)
    (changing : ¬Plane I q) (off : Skew (fun i=>G*m i) u) :
    Symmetry m I q v :=
  symmetry N hG hm ⟨Four.newton hG hm op conn h dq dv,late,distinct,limit⟩
    flat changing off.excludes

end Oar
