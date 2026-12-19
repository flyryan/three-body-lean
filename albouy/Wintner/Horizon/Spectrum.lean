module

public import Horizon.Numerator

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

def prism (m : Label → ℝ) (u : Row Label ℝ) (x y : V ℝ) (g : Profile) : ℝ[X] :=
  numerator (tri (row u x) (row u y) (act (groupK m u g) (row u y)))
    (tri (row (force m u) x) (row u y) (act (groupK m u g) (row u y))) g

lemma Separate.spectral_zero (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop, Flat (q t)) (e : row u n=0) (x : V ℝ) {k : ℝ}
    (z : row u y=row b n) (a : row (force m u) y=k • row u y) :
    ∑ g∈catalog m u, (prism m u x y g : ps)*invr g^5=0 := by
  have w := s.identity_four l h e x z a s.predict s.infer
  rw [inferred_eq,show predicted m u=collection m u (fun g => invr g^3) from rfl,
    ribbon,tri_sub₁,tri_mul₁,decompose_det,decompose_det,decompose_det,
    Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib] at w
  exact (Finset.sum_congr rfl (fun g hg => form_head (s.safe g hg) _ _)).trans w

theorem Separate.spectrum (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop, Flat (q t)) (e : row u n=0) {k : ℝ}
    (z : row u y=row b n) (a : row (force m u) y=k • row u y)
    (t : tri (row u x) (row u y) (row (force m u) x) ≠ 0) {g : Profile}
    (hg : g∈catalog m u) (mg : mixed g) :
    ∃ c : ℝ, act (groupK m u g) (row u y) = c • row u y := by
  obtain ⟨r,rn,rz⟩ := complex_root mg
  have w := isolate (f:=prism m u x y) s.safe (by decide : 0<5)
    (s.spectral_zero l h e x z a) hg rn rz
  unfold prism at w
  obtain ⟨p,q⟩ := numerator_kill rn rz w
  exact in_line t p q

end Horizon
