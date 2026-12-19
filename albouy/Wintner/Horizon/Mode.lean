module

public import Horizon.Rows
public import Horizon.Span

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

/-- A direction visible in the velocity diagram whose scalar projection
is an eigenvector of the mass-weighted force operator, modulo translations. -/
def Mode (m : Label → ℝ) (u : Row Label ℝ) :=
  ∃ (d : V ℝ) (k : ℝ), row u d≠0 ∧ row (force m u) d=k • row u d

theorem Separate.mode_at (s : Separate m I q v u) (l : Gives m q u b)
    (e : row u n=0) (ne : n≠0) (z : ¬ Plane I q) (h : ∀ᶠ t in atTop, Flat (q t))
    (g : tri (row u x) (row u y) (row (force m u) x)≠0) :
    ∃ (d : V ℝ) (k : ℝ),
      row u d = row b n ∧ row (force m u) d=k • row u d ∧
      tri (row u x) (row u d) (row (force m u) x)≠0 := by
  have r : row b n≠0 := fun t => z (s.plane l 0 n ne (row_iff.mp e) (row_iff.mp t))
  obtain ⟨i,j,_⟩ := ribbon_zero (s.identity l e h x y)
  have a := first_independent g i j r
  obtain ⟨α,β,w⟩ := in_span g i
  let d := α • x + β • y
  have k : row u d=row b n := by rw [row_add,row_scale,row_scale,w]
  obtain ⟨_,t,f⟩ := ribbon_zero (s.identity l e h x d)
  rw [k,diag3,zero_add,anti,neg_eq_zero] at t
  rw [anti,neg_eq_zero] at f
  obtain ⟨c,y⟩ := in_line a t f
  exact ⟨d,c,k,by rw [k,y],by rwa [k]⟩

theorem Separate.mode (s : Separate m I q v u) (z : ¬ Plane I q)
    (h : ∀ᶠ t in atTop, Flat (q t)) (d : Flat u)
    (g : tri (row u x) (row u y) (row (force m u) x)≠0) : Mode m u := by
  obtain ⟨n,ne,e⟩ := d
  obtain ⟨b,l⟩ := s.constant
  obtain ⟨w,k,_,r,t⟩ := s.mode_at (b:=b) l (row_iff.mpr e) ne z h g
  exact ⟨w,k,fun v => t (by simp [tri,v]),r⟩

end Horizon
