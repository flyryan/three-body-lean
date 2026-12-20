module

public import EqualStep.Reversal
public import Compass.Criterion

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


open Compass
variable {G : ℝ}

theorem Spaced.flat (d : Spaced u) (e : Apart u) : Flat u := by
  obtain ⟨x,y,z,l,h⟩:=(d.straight e).choose
  have n : y≠0 := by intro v; have a:=h.fn; rw [v,zero_dotProduct] at a; exact zero_ne_one a
  exact ⟨y,n,fun i j=>by rw [l i j,smul_dotProduct,h.ef,smul_zero]⟩

lemma pair_iff : (∀ i,m (flip i)=m i) ↔ m 0=m 3 ∧ m 1=m 2 := by
  refine ⟨fun k=>⟨(k 0).symm,(k 1).symm⟩,?_⟩
  rintro ⟨a,b⟩ i
  fin_cases i
  exact a.symm
  exact b.symm
  exact b
  exact a

theorem Spaced.required (d : Spaced u) (e : Apart u)
    (g : 0<G) (p : ∀ i,0<m i) (a : Realizable G m u) :
    ∀ i, m (flip i)=m i := by
  obtain ⟨T,q,v,h⟩:=a
  exact (reversal g p ⟨h.physical,eventually_gt_atTop _,e,h.linear⟩ d
    ((eventually_gt_atTop T).mono h.planar) h.changes).1

theorem Spaced.permutes (d : Spaced u) (p : ∀ i,0<m i) (h : ∀ i, m (flip i)=m i) :
    Permutes m u := by
  exact ⟨flip,⟨0,by decide⟩,h,(d.echoes.centered p h).lengths⟩

/-- Uniform in orientation, speed unit and drift. -/
theorem criterion (g : 0<G) (p : ∀ i,0<m i) (e : Apart u) (d : Spaced u) :
    Realizable G m u ↔ m 0=m 3 ∧ m 1=m 2 := by
  rw [←pair_iff]
  exact ⟨d.required e g p,fun h=>((unordered e).mpr
    ⟨d.flat e,d.permutes p h⟩).realize g p e⟩

end EqualStep
