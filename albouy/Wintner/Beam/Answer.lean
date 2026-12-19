module

public import Beam.Design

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
open Chords Finset
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}

theorem realize {a o c : ι} (p : Design m X Y a o c) (hm : ∀ i,0<m i) :
    ∃ T q v u, Separate m (Ioi T) q v u ∧
      (∀ t∈Ioi T,Model (q t) a o c X Y ∧ Model (v t) a o c X Y) ∧
      ¬Plane (Ioi T) q ∧ Straight u ∧ Independent m u := by
  obtain ⟨t,k,h⟩ := project p hm
  obtain ⟨T,q,v,s,g⟩ := Outbound.prescribe hm (away_speed k) (start X Y)
  exact ⟨T,q,v,_,s,preserve p t s g,no_plane p t s g,straight_speed _,free h⟩

/-- Sharp list for a moving plane with distinct collinear limiting
    velocities whose Newton forces do not form a homothety. -/
theorem mass_test {G : ℝ} (N : 3 < Fintype.card ι) (hg : 0<G) (hm : ∀ i,0<m i) :
    (∃ T q v u, Separate (fun i=>G*m i) (Ioi T) q v u ∧
      (∀ t∈Ioi T, leanOn (q t)) ∧ ¬Plane (Ioi T) q ∧
      Straight u ∧ Independent (fun i=>G*m i) u) ↔
      Pairs m ∨ Six m := by
  constructor
  · rintro ⟨T,q,v,u,s,w,np,k,d⟩
    obtain ⟨_,_,_,_,_,p,_⟩ := classification N hg s
      ((eventually_gt_atTop T).mono w) np k d
    exact p.allowed
  intro h
  obtain ⟨a,o,c,X,Y,p⟩ := supports_iff.mpr h
  obtain ⟨T,q,v,u,s,w,np,k,d⟩ := realize (p.scale G) (fun i=>mul_pos hg (hm i))
  exact ⟨T,q,v,u,s,fun t e=>stage (w t e).1,np,k,d⟩

#print axioms realize
#print axioms mass_test

end Beam
