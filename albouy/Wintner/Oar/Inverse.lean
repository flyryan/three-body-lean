module

public import Oar.Kernel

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


/-- The nonhorizontal part of the force operator is injective on the
two-dimensional span modulo constants, hence maps it onto itself. -/
lemma preimage (p : ∀ i,0<m i) (w : Apart u) (z : ∃ i j,Y i≠Y j)
    (fx : L.Holds X) (fy : L.Holds Y) (g : area L.o L.a L.c X Y≠0)
    (x : L.Holds (actOn m u (across Y) X)) (y : L.Holds (actOn m u (across Y) Y))
    (d : L.Holds (actOn m u (across Y) Z)) : L.Holds Z := by
  let A := actOn m u (across Y)
  have k : ∃ i j,area L.o i j (A X) (A Y)≠0 := by
    apply find_pivot
    intro r s a
    have e : Comb (A X) (A Y) (A 0) r s := by
      have t (i : ι) : A 0 i=0 := by simp [A,actOn,sliceSum,interaction]
      intro i j
      rw [t,t]
      linear_combination a j-a i
    have b := pullback p w z e
    have i := b L.a L.o
    have j := b L.c L.o
    simp only [Pi.zero_apply,sub_self] at i j
    constructor <;> apply mul_right_cancel₀ g <;> rw [zero_mul] <;> unfold area
    · linear_combination -(Y L.c-Y L.o)*i+(Y L.a-Y L.o)*j
    linear_combination (X L.c-X L.o)*i-(X L.a-X L.o)*j
  obtain ⟨i,j,l⟩ := k
  obtain ⟨r,s,t⟩ := x.join y d (base_area x y l)
  exact fx.both fy (pullback p w z t)

namespace Mode
variable (p : Mode m u b L x y z k a c)
include p
local notation "Y₀" => angle u y
local notation "X₀" => angle u x

lemma recovered (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) : L.res b=0 := by
  obtain ⟨T,q',v',d⟩ := p.companion s l e
  have t : L.Holds (angle (L.res b) x) := by
    refine preimage p.pitch.mass p.pitch.disjoint p.different p.pitch.hY p.pitch.hX p.base
      (p.collect (p.horizontal s l e) (fun _=>?_))
      (p.collect (p.vertical s l e) (fun _=>p.radial_y s l e))
      (p.collect (fun _=>p.recovered_mixed d) (p.recovered_pole d))
    exact contracted (p.radial_y s l e) (multiple (fun _ _ h=>(p.radial_direction h).1))
  have z : L.res (L.res b)=L.res b := by
    change L.res (b-L.project b)=_
    rw [map_sub,L.closed,sub_zero]
  funext i
  have g : angle (L.res b) x i=0 := by
    change L.res b i ⬝ᵥ x=0
    simpa only [←L.drop,z] using t i
  rw [p.resolved s l e i,g,zero_smul]
  rfl

theorem affine (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) : Chords.LocalAffine I q :=
  confined s (cell s l p.pitch.fit (fun _=>p.closed s l e) (p.recovered s l e))

end Mode

end Oar
