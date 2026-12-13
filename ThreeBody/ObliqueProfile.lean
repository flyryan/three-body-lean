module

public import ThreeBody.ObliqueSync
public import ThreeBody.PowerSecond

/-! # Gravity data for the inner layer at a perpendicular release -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

/-- A side measured in the same units as the outer Jacobi distance.
The signed shares for the two sides have opposite signs. -/
def sideSquare (P : Track) (t y b : ℝ) :=
  y^2 + P.ε * (2*b*y*P.a t*P.C t + b^2*P.ε*P.a t^2)

def cubeSlope (l r : ℝ) := (l^2 + l*r + r^2) / ((l+r) * l^3 * r^3)

/-- Exact law, with no assumption about a derivative of a distance or
any terms of a Taylor series of the force. -/
structure Profile (P : Track) (lam M b₁ b₂ t y l r : ℝ) : Prop where
  left : 0 ≤ l
  right : 0 ≤ r
  lsq : l^2 = sideSquare P t y b₁
  rsq : r^2 = sideSquare P t y b₂
  drive : P.g t = lam * y * cubeSlope l r * (2*y*P.C t + M*(P.ε*P.a t))

/-- The outer radius in initial units is 1 + o(ε²), uniformly before contact. -/
def Profiles {ι : Type*} (L : Filter ι) (p : ι → Track) (lam M : ℝ) : Prop :=
  ∃ b₁ b₂ : ℝ, b₁+b₂ = M ∧ b₁-b₂ = 1 ∧ ∃ y l r : ι → ℝ → ℝ,
    (∀ᶠ i in L, ∀ t ∈ Ioo 0 (p i).T,
      Profile (p i) lam M b₁ b₂ t (y i t) (l i t) (r i t)) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, ∀ t ∈ Ioo 0 (p i).T, |y i t - 1| ≤ δ * (p i).ε^2

def location (M : ℝ) := 7*M*(6-M^2)/4096
def offset (P : Track) (M : ℝ) := (P.C 0 + 7*M*P.ε/16)/P.ε^3
def correction (M v : ℝ) :=
  -(35*M*v^2/16) - 63*(1+3*M^2)*v/128 - 231*M*(1+M^2)/1024

lemma correction_center (M : ℝ) : correction M (-(7*M/16)) = -location M := by
  unfold correction location
  ring

lemma Profiles.restrict {ι : Type*} {L l : Filter ι} {p : ι → Track} {M : ℝ}
    (G : Profiles L p lam M) (hl : l ≤ L) : Profiles l p lam M := by
  obtain ⟨u,v,hs,hd,y,a,b,h,h'⟩ := G
  exact ⟨u,v,hs,hd,y,a,b,h.filter_mono hl,fun δ hδ => (h' δ hδ).filter_mono hl⟩

end ThreeBody.Release.Oblique
