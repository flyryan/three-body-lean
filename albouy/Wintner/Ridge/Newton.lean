module

public import Ridge.Barrier

@[expose] public section
noncomputable section
namespace Ridge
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

lemma scale_center {G : ℝ} (hg : G≠0) (m : ι→ℝ) (X : Row ι ℝ) :
    Chords.center (fun i=>G*m i) X=Chords.center m X := by
  simp only [Chords.center,←mul_sum,mul_smul,←Finset.smul_sum]
  rw [mul_inv, mul_smul, smul_comm G⁻¹, inv_smul_smul₀ hg]

theorem moving_plane [DecidableEq ι] {G : ℝ}
    (N : 4 < Fintype.card ι) (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I,Apart (q t))
    (dq : ∀ t∈I,HasDerivAt q (v t) t)
    (dv : ∀ t∈I,∀ i,HasDerivAt (fun r=>v r i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j-q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I) (distinct : Apart u)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (flat : ∀ᶠ t in atTop,∃ n : V ℝ,n ≠ 0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ n=0)
    (rank : breakUp (fun i=>G*m i) u) :
    (∃ n : V ℝ,n≠0 ∧ ∀ i j,(u i-u j) ⬝ᵥ n=0) ∧
      ∀ z : V ℝ,z≠0 → (∀ i j,(u i-u j) ⬝ᵥ z=0) →
        ∃ i,Tendsto (fun t=>(q t i-Chords.center m (q t)) ⬝ᵥ z) atTop (𝓝 0) := by
  have s : Separate (fun i=>G*m i) I q v u :=
    ⟨Four.newton hG hm op conn h dq dv,late,distinct,limit⟩
  obtain ⟨a,b⟩ := returns N s flat rank
  refine ⟨a,?_⟩
  intro z hz n
  obtain ⟨i,t⟩ := b z hz n
  refine ⟨i,?_⟩
  unfold altitude at t
  simpa only [scale_center hG.ne'] using t

end Ridge
