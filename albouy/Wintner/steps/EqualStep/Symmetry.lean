module

public import EqualStep.LevelEnd
public import EqualStep.RightAngle

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {s A ℓ a : ℝ} {P L N : Label→ps} {J : Label→Label→ps}


theorem signature_one (d : Signature r) (h : 0<r) : r=1 := by
  by_contra e
  obtain ⟨a,t,p,w,J,P,L,N,g,_,u,q,f⟩:=Pack.orthogonal d h e
  obtain ⟨_,_,k,v⟩:=Pack.Level.change g q f u
  exact Pack.Level.impossible v k q h e

theorem Central.matches (hc : Central m I q v u b ν) (d : Spaced u)
    (flat : ∀ᶠ t in atTop, leanOn (q t)) (np : ¬Plane I q) :
    ∃ A, 0<A ∧ ∀ i, m i=A*weights 1 i := by
  obtain ⟨σ,A,r,w,z⟩:=hc.reduction d flat np
  obtain rfl:=signature_one z w.right
  exact ⟨A,w.left,w.masses⟩

end EqualStep
