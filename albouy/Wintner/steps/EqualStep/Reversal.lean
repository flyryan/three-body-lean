module

public import EqualStep.Pairing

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


variable {G : ℝ}

lemma Echoes.centered (e : Echoes u) (p : ∀ i,0<m i) (h : ∀ i,m (flip i)=m i) :
    Chords.Central flip m u := Chords.central_of_common p h ⟨_,e.sum⟩

/-- Physical necessity for the full interval, in the order of the four
equally spaced escape velocities. No hypothesis on the corrected offsets. -/
theorem reversal (g : 0<G) (p : ∀ i, 0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (d : Spaced u)
    (flat : ∀ᶠ t in atTop, leanOn (q t)) (np : ¬Plane I q) :
    (∀ i,m (flip i)=m i) ∧
      ∀ t∈I, Chords.Central flip m (q t) ∧ Chords.Central flip m (v t) := by
  by_cases o : Beam.Independent (fun i=>G*m i) u
  · have b := Beam.classification (by decide) g s flat np (d.straight s.away) o
    obtain ⟨π,_,_,h,r⟩:=b.symmetry p
    have a:=d.actual s.away (tracks s (b₀:=m) (π:=π) (fun t ht=>(r t ht).1))
    subst π
    exact ⟨h,fun t ht=>⟨(r t ht).1,(r t ht).2.1⟩⟩
  obtain ⟨a,y⟩:=central_symmetry s d flat np o
  have h (i : Four.Label) : m (flip i)=m i := mul_left_cancel₀ g.ne' (a i)
  exact ⟨h,fun t ht=>⟨(y t ht).1.centered p h,(y t ht).2.centered p h⟩⟩

theorem moving_plane (g : 0<G) (p : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I,Apart (q t))
    (dq : ∀ t∈I,HasDerivAt q (v t) t)
    (dv : ∀ t∈I,∀ i,HasDerivAt (fun r=>v r i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j-q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I) (distinct : Apart u)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (flat : ∀ᶠ t in atTop,∃ n : V ℝ,n ≠ 0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ n=0)
    (np : ¬Plane I q) (d : Spaced u) :
    m 0=m 3 ∧ m 1=m 2 ∧ ∀ t∈I, Chords.Central flip m (q t) ∧ Chords.Central flip m (v t) := by
  obtain ⟨k,r⟩:=reversal g p ⟨Four.newton g p op conn h dq dv,late,distinct,limit⟩ d flat np
  exact ⟨(k 0).symm,(k 1).symm,r⟩

end EqualStep
