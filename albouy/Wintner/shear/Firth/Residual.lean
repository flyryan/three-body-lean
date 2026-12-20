module

public import Firth.Sketch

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
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}
variable {pp bb dd : ℝ → ι → ps} {jj : ℝ → ι → ι → ps}

/-- The leading non-affine acceleration determines the leading non-affine
    displacement. Both represent a component of the configuration divided by t. -/
def Rule (m X : ι→ℝ) (jj : ℝ→ι→ι→ps) (pp : ℝ→ι→ps) (L : Grid ι) :=
  ∀ (i : ι), ∀ n : ℕ, 0<n → ∀ r : ℝ,
    (∀ k<n, ∀ z, L.err (row (Strait.push m X (jj z) (pp z)) k) i = 0) →
    (∀ z, L.err (row (Strait.push m X (jj z) (pp z)) n) i = r) →
    ∀ z, ((n:ℝ)+1)*n*L.err (row (pp z) (n+1)) i=r

structure Layout (m X Y : ι→ℝ) (L : Grid ι) (β γ : ℝ)
    (pp bb dd : ℝ→ι→ps) (jj : ℝ→ι→ι→ps) : Prop where
  chart : ∀ z, Sketch X Y L β γ (pp z) (bb z) (dd z) (jj z)
  along : Rule m X jj pp L
  across : Rule m X jj (fun z => bump (bb z)) L
  far : Rule m X jj (fun z => bump (dd z)) L
  central : L.Holds (moment m X Y 0)

lemma residual (c : ∀ z, Track X Y N (edge X (pp z)) (leg r s))
    (d : ∀ z, Track X Y N (jj z) b₁)
    (low : Lower m X Y L N) (i : ι) (k : ℕ) (e : k≤N) (z : ℝ) :
    L.err (row (Strait.push m X (jj z) (pp z)) k) i =
    times r s b₁ k * L.err (moment m X Y k) i := by
  rw [push_row]
  exact ((c z).first (d z) _ e).response (fun _ h=>low _ (h.trans_le e)) i

lemma respond (a : Rule m X jj pp L) (c : ∀ z, Track X Y (N+1) (edge X (pp z)) (leg r s))
    (d : ∀ z, Track X Y (N+1) (jj z) b₁)
    (low : Lower m X Y L (N+1)) (i : ι) (z : ℝ) :
    (N+2:ℝ)*(N+1:ℝ)*L.err (row (pp z) (N+2)) i =
    times r s b₁ (N+1) * L.err (moment m X Y (N+1)) i := by
  have t := a i (N+1) (by omega) _ (fun k hk z => by
    rw [residual c d low i _ hk.le z,low k hk,mul_zero]) (residual c d low i _ le_rfl) z
  simpa only [Nat.cast_add,Nat.cast_one,show (N:ℝ)+1+1=N+2 by ring] using t

lemma respond_late (a : Rule m X jj (fun z => bump (dd z)) L)
    (c : ∀ z, Track X Y (N+1) (edge X (dd z)) (leg γ 0))
    (d : ∀ z, Track X Y (N+1) (jj z) b₁)
    (low : Lower m X Y L (N+1)) (i : ι) (z : ℝ) :
    (N+3:ℝ)*(N+2:ℝ)*L.err (row (dd z) (N+2)) i =
    γ*b₁ (N+1) * L.err (moment m X Y (N+1)) i := by
  have t := a i (N+2) (by omega) (γ*b₁ (N+1) * L.err (moment m X Y (N+1)) i)
    (fun k hk z => by
      rw [push_bump]
      cases k with
      | zero => simp [bump_head,Grid.err]
      | succ k =>
        have e : k<N+1 := by omega
        rw [bump_row,residual c d low i _ e.le z,low k e,mul_zero])
    (fun z => by
      rw [push_bump,bump_row,residual c d low i _ le_rfl z]
      simp [times]) z
  rw [bump_row] at t
  simpa only [Nat.cast_add,Nat.cast_ofNat,show (N:ℝ)+2+1=N+3 by ring] using t

end Firth
