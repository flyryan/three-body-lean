module

public import ThreeBody.SpatialForecastChoice

/-! # The two candidates both occur and exchange once -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Precise.Duel

open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps
open Lookup Reduce.Seven
open Tilt (mass initial)
open Tidal.BoundedPair (lengthAt)

variable {p k : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

structure Answer (c k : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (τ : ℕ → ℝ) : Prop where
  ordered : StrictMono τ
  positive : ∀ n, 0 < τ n
  passes : ∀ t > 0, IsLocalMin (lengthAt f) t ↔ ∃ n, t = τ n
  safe : ∀ t ≥ 0, t ∈ D ∧ Sundman.ordinary (f t)
  size : minimum f ∈ Ioo (102/10^30) (170/10^30)
  rule : ∀ t, Hit f t ↔ (t = τ 19639 ∧ c ≤ k) ∨ (t = τ 19640 ∧ k ≤ c)

theorem law (H : Signal p) (hk : k ∈ band) (F : Sweep p k) :
    Answer (cut (Curve.constant H.one) 19639) k F.D F.f F.date := by
  obtain ⟨o,ho,hl,hu,he⟩ := check_ok two
  have h := correct F H ho (bounds hk)
  have ht : 0 < o.lo := lt_trans (by norm_num) hl
  refine ⟨h.ordered,F.date_pos,h.passes,
    fun t ht' => ⟨(h.future t ht').1,(h.future t ht').2.2 ht⟩,⟨?_,?_⟩,?_⟩
  · have hh : ((102/10^30 : ℚ) : ℝ) < (o.lo : ℝ) := by exact_mod_cast hl
    push_cast at hh
    exact hh.trans_le h.enclosed.1
  · have hh : (o.hi : ℝ) < ((170/10^30 : ℚ) : ℝ) := by exact_mod_cast hu
    push_cast at hh
    exact h.enclosed.2.trans_lt hh
  have hc := (report (Curve.constant H.one) F).compare 19639 19640 (by decide)
  intro t
  refine choose (F.date_pos _).le (F.date_pos _).le h.found ?_ hc.1 hc.2.2 t
  intro s hs
  obtain ⟨n,hn,rfl,_⟩ := h.covered s hs
  rw [he] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  exact hn.imp (congrArg F.date) (congrArg F.date)

def Change (p : ℝ) :=
  ∃ c ∈ Ioo (reading-11/10^16) (reading+8/10^16), ∀ k ∈ band,
    (∃ D f τ, MaximalFlight mass initial (Tilt.velocity p k) D f ∧ Answer c k D f τ) ∧
    ∀ D f, MaximalFlight mass initial (Tilt.velocity p k) D f → ∃ τ, Answer c k D f τ

theorem complete (H : Signal p) : Change p := by
  refine ⟨_,inside H,fun k hk => ?_⟩
  obtain ⟨_,ho,_⟩ := check_ok two
  have hm := zone_allowed (domain ho (bounds hk)).1
  let g := Curve.constant H.one
  obtain ⟨F⟩ := g.pull hm
  refine ⟨⟨_,_,_,F.trial.run,law H hk F⟩,?_⟩
  intro D f h
  obtain ⟨G,rfl,rfl⟩ := from_launch g hm h
  exact ⟨_,law H hk G⟩

end Tidal.Shooting.Precise.Duel

end ThreeBody.Space
