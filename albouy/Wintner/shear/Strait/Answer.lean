module

public import Strait.Primed

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

/-- At a collision-free lineup, coplanarity in even one neighborhood suffices.
    Every exceptional shear belongs to a finite set depending only on the
    number of bodies. -/
theorem obstruction (p : Four.Physical m I q v) (r : t∈I)
    (a : Straight (q t)) (f : ∀ᶠ s in 𝓝 t,leanOn (q s)) (np : ¬Plane I q)
    (o : ι) :
    (∃ β, Slope (q t) (v t) β) ∧
    (¬ Chords.LocalAffine I q → ∀ β, Slope (q t) (v t) β →
      ∃ k < (Fintype.card ι).choose 2,(wave k).eval β=0) := by
  refine ⟨normalize p r np f o a,?_⟩
  rintro h β ⟨i,x,y,z,α,γ,g⟩
  by_contra! b
  exact h (local_chart p r f np g (fun k hk => b k (lt_of_lt_of_le hk (dir_card _ _))))

theorem moving_plane [DecidableEq ι] {G : ℝ}
    (N : 3 < Fintype.card ι) (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I, Four.Apart (q t))
    (dq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (dv : ∀ t ∈ I, ∀ i, HasDerivAt (fun u => v u i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j - q t i)) t)
    (np : ¬Plane I q) (r : t∈I) (f : ∀ᶠ s in 𝓝 t,leanOn (q s))
    (a : Slope (q t) (v t) β) (b : Regular ((Fintype.card ι).choose 2) β) :
    ((Fintype.card ι=4 ∨ Fintype.card ι=5) ∨ Fintype.card ι=7) ∧
      (Chords.Pairs m ∨ Chords.Six m) ∧
      ∃ σ : Equiv.Perm ι, σ ≠ 1 ∧ Function.Involutive σ ∧ (∀ i,m (σ i)=m i) ∧
        ∀ t∈I, Chords.Central σ m (q t) ∧ Chords.Central σ m (v t) ∧
          ∀ i j,len (q t (σ i)-q t (σ j))=len (q t i-q t j) := by
  obtain ⟨o,x,y,z,α,γ,g⟩ := a
  apply Chords.symmetry N hG hm op conn h dq dv np
  exact local_chart (Four.newton hG hm op conn h dq dv) r f np g
    fun k hk => b _ (lt_of_lt_of_le hk (dir_card _ _))

end Strait
