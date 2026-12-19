module

public import Oar.Axes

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

/-- The force on the limiting diagram is diagonal in axes adapted to the
observed normal displacement. Both axes are measured in the plane of velocities. -/
def Principal (m : ι → ℝ) (u : Row ι ℝ) (q : ℝ → Row ι ℝ) :=
  ∃ (x y z : V ℝ) (a k : ℝ), z≠0 ∧ (∀ i j,(u i-u j) ⬝ᵥ z=0) ∧ coordinates x y z ∧
    x ⬝ᵥ x=1 ∧ y ⬝ᵥ y=1 ∧ x ⬝ᵥ y=0 ∧ x ⬝ᵥ z=0 ∧ y ⬝ᵥ z=0 ∧
    (∀ i j,Tendsto (fun t=>(q t i-q t j) ⬝ᵥ z) atTop (𝓝 (angle u y i-angle u y j))) ∧
    Comb (angle u x) (angle u y) (angle (force m u) x) a 0 ∧
    Comb (angle u x) (angle u y) (angle (force m u) y) 0 k

lemma resolve (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (r : ¬Straight u) (np : ¬Plane I q)
    (n : ¬breakUp m u) (o : ι) : Chords.LocalAffine I q ∨ Principal m u q := by
  obtain ⟨x,y,z,ax⟩ := horizon o s l e r np
  obtain ⟨i,j,w⟩ := Sail.pivot r ax.axes ax.plane o
  let L := Beam.frame w
  obtain ⟨f,g⟩ := Beam.own w
  have ha : L.Holds (angle (force m u) x) := by
    apply Sail.hold f g w
    intro σ
    rw [cycle]
    exact by_contra fun bad=>n ⟨σ,x,y,bad⟩
  have hk : L.Holds (angle (force m u) y) := by
    apply Sail.hold f g w
    intro σ
    rw [cycle,anti1]
    exact neg_eq_zero.mpr (by_contra fun bad=>n ⟨σ,y,x,bad⟩)
  obtain ⟨a,c,r₁⟩ := f.join g ha w
  obtain ⟨d,k,r₂⟩ := f.join g hk w
  by_cases hd : d=0
  · subst d
    by_cases hc : c=0
    · subst c
      refine .inr ⟨x,y,z,a,k,ax.normal,ax.plane,ax.axes,ax.unit,ax.unit',ax.xy,ax.xz,ax.yz,?_,r₁,r₂⟩
      intro i j
      rw [←ax.align i j]
      exact limiting l ax.plane i j
    have pitch : Pitch m u L y x z k 0 c a := by
      refine ⟨s.run.mass,s.away,?_,ax.plane,g,f,?_,?_,?_,hc⟩
      · intro h h₀
        exact (ax.axes h h₀).trans (add_comm _ _)
      · change area o i j (angle u y) (angle u x)≠0
        intro bad
        apply w
        unfold area at *
        linear_combination -bad
      · exact fun i j=>(r₂ i j).trans (add_comm _ _)
      exact fun i j=>(r₁ i j).trans (add_comm _ _)
    have mode : Mode m u b L x y z k a c := ⟨pitch,ax.align,ax.unit,ax.xy,ax.xz,ax.normal⟩
    exact .inl (mode.affine s l e)
  have pitch : Pitch m u L x y z a c d k :=
    ⟨s.run.mass,s.away,ax.axes,ax.plane,f,g,w,r₁,r₂,hd⟩
  exact .inl (confined s (pitch.affine s l e ax.align))

theorem classification {G : ℝ} (N : 3<Fintype.card ι) (hG : 0<G)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (r : ¬Straight u)
    (n : ¬breakUp (fun i=>G*m i) u) (d : ¬Principal (fun i=>G*m i) u q) :
    Chords.History m I q v := by
  obtain ⟨b,l⟩ := s.constant
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card ι)
  exact (Chords.local_iff s.run hG N np).mp ((resolve s l e r np n o).resolve_right d)

end Oar
