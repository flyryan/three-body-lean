module

public import Crown.Oblong

@[expose] public section
noncomputable section
namespace Crown
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

open Ridge
open scoped Classical
variable {a' j' : ι}
local notation "U" => angle u x
local notation "T" => tall m u y
local notation "Z'" => offset m u x k
local notation "list" => Hit (angle u x) (tall m u y) (offset m u x k)
variable {τ : Equiv.Perm ι} (p : Frame m u b x y z k)

structure Pairing (m : ι→ℝ) (u : Row ι ℝ) (x y : V ℝ) (k : ℝ) (τ : Equiv.Perm ι) : Prop where
  rev : ∀ i,τ (τ i)=i
  twin : ∀ i,Twin (angle u x) (tall m u y) (offset m u x k) m i (τ i)
  move : ∃ i,τ i≠i
  zero : ∃ i,tall m u y i=0

lemma Pairing.mass (r : Pairing m u x y k τ) (i : ι) : m (τ i)=m i := (r.twin i).eq

include p in
lemma match_velocity (s : Separate m I q v u) (h : ∀ᶠ t in atTop,leanOn (q t))
    (l : Gives m q u b) (w : ∃ i,T i=0) :
    ∃ τ, Pairing m u x y k τ := by
  obtain ⟨i,g⟩ := w
  have c := p.chart s l h
  obtain ⟨r,a,t⟩ := Ridge.choose c
  have m' := (responses p.toOriented s l h).all c t g
  let τ := (twice c m).toPerm
  have d (i : ι) : Twin U T Z' m i (τ i) := chosen (m' i)
  refine ⟨τ,twice c m,d,?_,i,g⟩
  by_contra! no
  have q₀ (i) : T i=0 := by
    have n := (d i).north
    rw [no i] at n
    linarith
  obtain ⟨a,e,j,_⟩ := c.uneven
  exact j ((q₀ a).trans (q₀ e).symm)

include p in
lemma Frame.matching (N : 4<Fintype.card ι) (s : Separate m I q v u)
    (h : ∀ᶠ t in atTop,leanOn (q t)) (l : Gives m q u b) :
    ∃ τ, Pairing m u x y k τ := by
  apply match_velocity p s h l
  by_contra! t
  exact N.not_ge (p.obstruction s l h t)

end Crown
