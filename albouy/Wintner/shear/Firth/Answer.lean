module

public import Firth.Window
public import Beam.Motion

@[expose] public section
noncomputable section
namespace Firth
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset Strait
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}
variable {pp bb dd : ℝ → ι → ps} {jj : ℝ → ι → ι → ps}
variable {μ : ℝ}

/-- A non-affine motion with distinct collinear limiting velocities requires
both a central limiting configuration and an exceptional transverse shear. -/
theorem obstruction (p : Separate m I q v u) (r : Straight u)
    (f : ∀ᶠ t in atTop,leanOn (q t)) (np : ¬Plane I q) (o : ι)
    (w : ¬ Chords.LocalAffine I q) :
    (∃ μ, CenteredLine m u μ) ∧
    ∀ b, Gives m q u b → (∃ β, Slope u b β) ∧
      ∀ β, Slope u b β → ∃ k < (Fintype.card ι).choose 2,(wave k).eval β=0 := by
  have ne : ¬Beam.Independent m u := fun h => w (Beam.affinity o p f np r h)
  unfold Beam.Independent at ne
  obtain ⟨μ,a⟩ := not_not.mp ne
  have c : CenteredLine m u μ := a
  refine ⟨⟨μ,c⟩,fun b l => ⟨Firth.normalize p l f c np o r,?_⟩⟩
  rintro β ⟨i,x,y,z,α,γ,g⟩
  by_contra! d
  exact w (Firth.local_chart p l f c g np (fun k hk => d k (lt_of_lt_of_le hk (dir_card _ _))))

theorem affine (p : Separate m I q v u) (f : ∀ᶠ t in atTop,leanOn (q t)) (np : ¬Plane I q)
    (l : Gives m q u b) (a : Slope u b β) (g : Regular ((Fintype.card ι).choose 2) β) :
    Chords.LocalAffine I q := by
  obtain ⟨o,x,y,z,α,γ,h⟩ := a
  by_cases r : Beam.Independent m u
  · have v : Straight u := ⟨x,fun t => by
      have n:=h.orthogonal.en;rw [t,zero_dotProduct] at n;exact zero_ne_one n,
      fun i j => ⟨_,h.line i j⟩⟩
    exact Beam.affinity o p f np v r
  unfold Beam.Independent at r
  obtain ⟨μ,a⟩ := not_not.mp r
  exact Firth.local_chart p l f (μ:=μ) a h np (fun k hk => g k (lt_of_lt_of_le hk (dir_card _ _)))

theorem moving_plane [DecidableEq ι] {G : ℝ}
    (N : 3 < Fintype.card ι) (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I, Four.Apart (q t))
    (dq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (dv : ∀ t ∈ I, ∀ i, HasDerivAt (fun u => v u i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j - q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I) (distinct : Apart u)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (np : ¬Plane I q) (f : ∀ᶠ s in atTop,leanOn (q s))
    (offset : Gives (fun i=>G*m i) q u b)
    (a : Slope u b β) (g : Regular ((Fintype.card ι).choose 2) β) :
    ((Fintype.card ι=4 ∨ Fintype.card ι=5) ∨ Fintype.card ι=7) ∧
      (Chords.Pairs m ∨ Chords.Six m) ∧
      ∃ σ : Equiv.Perm ι, σ ≠ 1 ∧ Function.Involutive σ ∧ (∀ i,m (σ i)=m i) ∧
        ∀ t∈I, Chords.Central σ m (q t) ∧ Chords.Central σ m (v t) ∧
          ∀ i j,len (q t (σ i)-q t (σ j))=len (q t i-q t j) := by
  apply Chords.symmetry N hG hm op conn h dq dv np
  exact affine ⟨Four.newton hG hm op conn h dq dv,late,distinct,limit⟩ f np offset a g

#print axioms obstruction
#print axioms moving_plane

end Firth
