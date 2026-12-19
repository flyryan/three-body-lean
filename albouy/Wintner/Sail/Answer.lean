module

public import Sail.Actual

@[expose] public section
noncomputable section
namespace Sail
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

open Chords
variable {a o c : ι}

theorem realize (p : Design m X Y a o c) (hm : ∀ i,0<m i) :
    ∃ T q v u, Separate m (Ioi T) q v u ∧
      (∀ t∈Ioi T,Model (q t) a o c X Y ∧ Model (v t) a o c X Y) ∧
      ¬Plane (Ioi T) q ∧ ¬Straight u ∧ test m u q := by
  obtain ⟨t,k,h⟩ := Beam.project p hm
  have d : Beam.cast X Y t a≠Beam.cast X Y t o := by
    obtain ⟨ax,ay,bx,by0,_⟩ := p.normalized
    simp [Beam.cast,ax,ay,bx,by0]
  obtain ⟨r,e,w⟩ := source k d h Y
  obtain ⟨T,q,v,s,g⟩ := Outbound.prescribe hm (apart k Y r) (transverse_start (Beam.cast X Y t))
  obtain ⟨A,B⟩ := positions p t r
  exact ⟨T,q,v,_,s,preserve p s g A B,free_plane p t e s g,rank_two p t e,
    (alternative g).mpr (swing_start w)⟩

/-- Sharp list for rank-two ejection under the normal offset test. -/
theorem mass_test {G : ℝ} (N : 3 < Fintype.card ι) (hg : 0<G) (hm : ∀ i,0<m i) :
    (∃ T q v u, Separate (fun i=>G*m i) (Ioi T) q v u ∧
      (∀ t∈Ioi T, leanOn (q t)) ∧ ¬Plane (Ioi T) q ∧
      ¬Straight u ∧ test (fun i=>G*m i) u q) ↔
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

end Sail
