module

public import Crown.Reflect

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

/-- A half-turn already permutes all relative limiting velocities. -/
theorem velocity (N : 4<Fintype.card ι) (s : Separate m I q v u)
    (h : ∀ᶠ t in atTop,leanOn (q t)) (np : ¬Plane I q) (w : breakUp m u) :
    ∃ (τ : Equiv.Perm ι) (x : V ℝ), (∀ i,τ (τ i)=i) ∧ (∀ i,m (τ i)=m i) ∧
      (∃ i,τ i≠i) ∧ x ⬝ᵥ x=1 ∧ Linked τ x false u := by
  obtain ⟨b,l⟩ := s.constant
  obtain ⟨x,y,z,k,p⟩ := start h s l np w
  obtain ⟨τ,a⟩ := p.matching N s h l
  exact ⟨τ,x,a.rev,a.mass,a.move,p.norm,a.link p⟩

#print axioms Crown.velocity

end Crown
