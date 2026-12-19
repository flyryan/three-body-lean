module

public import Ridge.Present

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

/-- The signed height above the plane through the center of mass
parallel to the plane of limiting velocities, scaled by the normal's length. -/
def altitude (m : ι→ℝ) (q : ℝ→Row ι ℝ) (z : V ℝ) (i : ι) (t : ℝ) :=
  (q t i-Chords.center m (q t)) ⬝ᵥ z

lemma weighted (hm : ∀ j,0<m j) (X : ι→ℝ) (i : ι) :
    level m X i = (∑ j,m j*(X i-X j))/(∑ j,m j) := by
  have e : (∑ j,m j)≠0 := (sum_pos (fun j _=>hm j) ⟨i,mem_univ _⟩).ne'
  simp only [level,mul_sub,sum_sub_distrib,←sum_mul]
  rw [sub_div,mul_div_cancel_left₀ _ e]

lemma altitude_limit (s : Separate m I q v u) (l : Gives m q u b)
    (n : ∀ i j,(u i-u j) ⬝ᵥ z=0) (i : ι) :
    Tendsto (altitude m q z i) atTop (𝓝 (level m (angle b z) i)) := by
  have e (t : ℝ) : altitude m q z i t = level m (angle (q t) z) i := by
    simp only [altitude,Chords.center,level,sub_dotProduct,sum_dotProduct,smul_dotProduct,
      angle,smul_eq_mul,div_eq_inv_mul]
  simp_rw [show altitude m q z i = fun t=>level m (angle (q t) z) i from funext e,
    weighted s.run.mass]
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro j _
  simpa only [sub_dotProduct,angle] using (Sail.limiting l n i j).const_mul (m j)

theorem returns (N : 4<Fintype.card ι) (s : Separate m I q v u)
    (h : ∀ᶠ t in atTop,leanOn (q t)) (w : breakUp m u) :
    leanOn u ∧ ∀ z : V ℝ,z≠0 → (∀ i j,(u i-u j) ⬝ᵥ z=0) →
      ∃ i,Tendsto (altitude m q z i) atTop (𝓝 0) := by
  refine ⟨normal_exists s h w,?_⟩
  intro z hz n
  obtain ⟨b,l⟩ := s.constant
  by_contra! a
  obtain ⟨_,_,_,_,p,d⟩ := present s l h w hz n (fun i g =>
    a i (g ▸ altitude_limit s l n i))
  exact (not_lt_of_ge (p.obstruction s l h d)) N

end Ridge
