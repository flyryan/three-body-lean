module

public import ThreeBody.SpaceFlyoutWaveQueries

/-! # Independent precisions for the speed budget and for the final enclosure -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
namespace Query

/-- Use the supplied exact speed when possible. A coarse speed envelope
suffices for the error budget at prescribed energy. In particular, increasing
the launch precision need never grow the denominators in the tail proof. -/
def budget : Query → Speed
  | .speed p => ⟨p,p⟩
  | .energy e => ((Query.energy e).input 12).sweep 12

variable {d : Query} {r : Result} {N i : ℕ}

lemma budget_ok (h : d.Fits p k) : d.budget.Allows p := by
  match d with
  | .speed s =>
    have he : p = (s:ℝ) := h.2
    have hp : 1 ≤ p := by obtain ⟨D,f,g⟩ := h.1;exact g.fast
    rw [he] at hp
    have ht : 0 < (s:ℝ) := lt_of_lt_of_le zero_lt_one hp
    exact ⟨by exact_mod_cast ht,he.ge,he.le⟩
  | .energy e => exact Request.sweep_ok h.1 (matches_input h 12) (by decide)

def estimate (d : Query) (n N rounds : ℕ) : Option Result :=
  if d.valid && (0 < n) then
    (proposal ⟨d.budget,N⟩).map fun f => report n (f.iterate (d.input n) n rounds)
  else none

theorem estimate_ok (hs : d.estimate n N i = some r) :
    (∃! y : ℝ × ℝ, d.Fits y.1 y.2) ∧
    (∀ {p k : ℝ}, d.Fits p k → r.contains k) := by
  rw [estimate] at hs
  split at hs
  next hv =>
    obtain ⟨hd,hn⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp hs
    refine ⟨unique hd,?_⟩
    intro p k h
    have hm := Formula.iterate_ok h.1 (matches_input h n) (of_decide_eq_true hn)
      (proposal_sound (budget_ok h) h.1 hf) i
    rw [Result.contains,report]
    dsimp only
    rw [readQ_eq,readQ_eq]
    exact ⟨hm.left,hm.right⟩
  contradiction

end Query

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
