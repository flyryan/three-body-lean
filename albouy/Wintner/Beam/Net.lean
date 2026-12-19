module

public import Beam.Rail

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}

variable {L : Grid ι} {X Y Z : ι → ℝ} {k : ι → ι → ℝ}

structure Net (m : ι → ℝ) (u : Row ι ℝ) (L : Grid ι) (x : V ℝ) : Prop where
  line : Line x u
  unit : x ⬝ᵥ x=1
  apart : Apart u
  first : L.Holds (angle u x)
  second : L.Holds (angle (force m u) x)
  basis : area L.o L.a L.c (angle u x) (angle (force m u) x)≠0
  edges : ∀ d∈slopes (rel (angle u x) (angle (force m u) x)),
    L.Holds (group m u (rel (angle u x) (angle (force m u) x)) d (angle u x))

lemma capture (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop,leanOn (q t)) (a : Line x u) (r : x ⬝ᵥ x=1)
    (j : Independent m u) {t d : ℝ} (e : ∀ i,u i ⬝ᵥ y=t) (f : ∀ i,u i ⬝ᵥ z=d)
    {o i c : ι} (w : area o i c (angle b y) (angle b z)≠0) :
    Net m u (frame w) x := by
  have h₁ := (fit w _).mpr (fun r => (origin s l h e f (pick o i c r) x).1)
  have h₂ := (fit w _).mpr (fun r => (origin s l h e f (pick o i c r) x).2)
  exact ⟨a,r,s.away,h₁,h₂,left_basis _ (area_ne_left w) a s.away j h₁ h₂,
    fun _ i => group_x s l h (a.aligned s.away m) e f w x i⟩

lemma Net.affine (n : Net m u L x) (w : L.Holds Y) :
    ∃ p r,Comb (angle u x) (angle (force m u) x) Y p r :=
  n.first.join n.second w n.basis

lemma Net.projection (n : Net m u L x) (w : L.Holds Y)
    {d : ℝ} (h : d∈slopes (rel (angle u x) (angle (force m u) x))) :
    L.Holds (group m u (rel (angle u x) (angle (force m u) x)) d Y) := by
  obtain ⟨p,r,b⟩ := n.affine w
  let g := group m u (rel (angle u x) (angle (force m u) x)) d
  have e (i : ι) : g Y i=(p+r*d)*g (angle u x) i := by
    dsimp only [g,group]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split
    next e =>
      have k := quotient (A:=angle (force m u) x) (n.line.inject n.apart) i j
      rw [e] at k
      simp only [interaction,b j i,k]
      ring
    simp
  have a : L.Holds (g (angle u x)) := n.edges d h
  refine a.both (p:=p+r*d) (r:=0) a ?_
  intro i j
  change g Y i-g Y j=_
  rw [e,e,zero_mul,add_zero,mul_sub]

end Beam
