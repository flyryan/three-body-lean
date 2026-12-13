module

public import ThreeBody.SpaceNewtonSurfaceFast
public import ThreeBody.SpaceNewtonEventResult

/-! # The seven-visit initial-value example, with 14 transverse crossings. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

open Enclosures (Problem)
variable {P₀ : Problem} {h₀ : P₀.Valid} {T γ eQ eV : ℚ}

variable {a : Fin (ms.length+1) → ℝ} {τ : Fin ms.length → ℝ}

namespace Surface

variable {q : Pair} {e y₀ y₁ y₂ y₃ u₁ u₂ : ℝ}

variable {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Ports}
  {σ₀ σ₁ : State} {k₀ : Query}

variable {arr dep : Fin ms.length → ℝ}

open Enclosures.TestFlight (problem)

/-- Run the original strict end tolerances and the independent surface test. -/
def sevenWith (ws : Fin records.length → Ports) (gs : List Panel) : Option Box := do
  let b ← sevenCheck gs
  let t ← gs.foldlM fastStep (start records stops ws)
  if finish records stops ws t then return b else none

lemma sevenWith_ok {ws : Fin records.length → Ports}
    (h : sevenWith ws gs = some B₁) :
    sevenCheck gs = some B₁ ∧ accept records stops ws gs = true := by
  unfold sevenWith at h
  rw [fastStep_eq] at h
  obtain ⟨b,hb,ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,hs,he⟩ := Option.bind_eq_some_iff.mp ht
  split at he
  next hh =>
    cases he
    refine ⟨hb,?_⟩
    unfold accept
    rw [hs]
    exact hh
  contradiction

theorem seven_complete {ws : Fin records.length → Ports}
    (h : sevenWith ws gs = some B₁) :
    ∃! F, SevenResult F B₁ ∧ (∃ arr τ dep, Profile F 0 12 records ws arr τ dep) ∧
      (contacts F 0 12).ncard = 14 ∧ (events F 0 12).ncard = 21 := by
  obtain ⟨hc,hs⟩ := sevenWith_ok h
  obtain ⟨f,hf,hu⟩ := seven_from_start hc
  have hd : (problem 1).Flight (Enclosures.TestFlight.valid 1) univ f :=
    (Enclosures.TestFlight.flight_iff _ _ _).mpr (by simpa using hf.flight)
  obtain ⟨hw,hr⟩ := sevenCheck_ok hc
  obtain ⟨hm,hv⟩ := confirmed hr
  obtain ⟨arr,τ,dep,hp⟩ := accept_ok hd
    (show verify (problem 1) 12 (841/100000) (6/10^24) (4/10^23) gs = some B₁ from hv)
    hm hw hs
  rw [Rat.cast_ofNat] at hp
  exact ⟨f,⟨hf,⟨arr,τ,dep,hp⟩,hp.crossing_count,hp.event_count⟩,fun y hy => hu y hy.1⟩

end Surface

end Newton

end ThreeBody.Space
