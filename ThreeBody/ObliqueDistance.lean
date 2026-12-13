module

public import ThreeBody.ObliquePair

/-! # A finite distance between two putative binary releases -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Binary

variable {P Q : Branch} {a : ℝ → ℝ} {T ε s lam K L : ℝ}

def distance (P Q : Branch) (a : ℝ → ℝ) (T : ℝ) :=
  sSup (delta P Q a '' (Ioo 0 T))

def ratio (P Q : Branch) (t : ℝ) := P.u t / Q.u t

/-- Coefficients of ε³ times the comparison distance. -/
def clockCost (s K : ℝ) := 6*K/s
def spinCost (s lam K : ℝ) := K * (4*lam + K^2 * clockCost s K)
def speedCost (s K : ℝ) := K * (K + K * clockCost s K)
def outerCost (s K : ℝ) := K * (speedCost s K + K * clockCost s K)

def angleRate (s lam K : ℝ) :=
  spinCost s lam K * K * (1+K) + K*K*(1+K) + K*K*K + K*K*(1+K)*clockCost s K

def angleCost (s lam K : ℝ) := K * angleRate s lam K

def cost (s lam K : ℝ) :=
  K^2 * clockCost s K +
    3*lam*(2*angleCost s lam K + outerCost s K + speedCost s K + spinCost s lam K)

lemma clock_pos (hs : 0 < s) (hk : 0 < K) : 0 < clockCost s K := by
  unfold clockCost
  positivity

lemma spin_pos (hs : 0 < s) (hl : 0 < lam) (hk : 0 < K) : 0 < spinCost s lam K := by
  unfold spinCost
  have := clock_pos hs hk
  positivity

lemma speed_pos (hs : 0 < s) (hk : 0 < K) : 0 < speedCost s K := by
  unfold speedCost
  have := clock_pos hs hk
  positivity

lemma cost_pos (hs : 0 < s) (hl : 0 < lam) (hk : 0 < K) : 0 < cost s lam K := by
  have := clock_pos hs hk
  have := spin_pos hs hl hk
  have := speed_pos hs hk
  unfold cost angleCost angleRate outerCost
  positivity

lemma delta_nonneg (P Q : Branch) (a : ℝ → ℝ) (t : ℝ) : 0 ≤ delta P Q a t := by
  unfold delta
  positivity

lemma spin_delta (ha : 0 < a t) :
    |P.H t - Q.H t| ≤ delta P Q a t * a t^2 := by
  apply (div_le_iff₀ (sq_pos_of_pos ha)).mp
  unfold delta
  exact le_add_of_nonneg_left (by positivity)

namespace Pair
variable (N : Pair P Q a T ε s lam K)
include N

lemma kpos : 0 < K := N.time.trans_le N.cap

lemma a_decreases : AntitoneOn a (Icc 0 T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) N.ac
  · intro x hx
    rw [interior_Icc] at hx
    exact (N.da x hx).differentiableAt.differentiableWithinAt
  intro x hx
  rw [interior_Icc] at hx
  rw [(N.da x hx).deriv]
  exact neg_nonpos.mpr (N.left.speed _ hx).le

lemma distance_finite : BddAbove (delta P Q a '' (Ioo 0 T)) := by
  refine ⟨K+K+(K+K)+(K+K)+(K*ε^3+K*ε^3),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨hc,_,hr,hv,_⟩ := N.left.bounds x hx
  obtain ⟨hc',_,hr',hv',_⟩ := N.right.bounds x hx
  have hh := (abs_sub _ _).trans (add_le_add (N.left.spin _ hx) (N.right.spin _ hx))
  rw [← add_mul] at hh
  exact add_le_add (add_le_add (add_le_add
    ((abs_sub _ _).trans (add_le_add hc hc')) ((abs_sub _ _).trans (add_le_add hr hr')))
    ((abs_sub _ _).trans (add_le_add hv hv')))
      ((div_le_iff₀ (sq_pos_of_pos (N.gap _ hx).1)).mpr hh)

lemma site_limit (ht : t ∈ Ioo 0 T) :
    delta P Q a t ≤ distance P Q a T :=
  le_csSup N.distance_finite (mem_image_of_mem _ ht)

lemma distance_nonneg : 0 ≤ distance P Q a T := by
  obtain ⟨x,hx,hx'⟩ := exists_between N.time
  exact (delta_nonneg _ _ _ x).trans (N.site_limit ⟨hx,hx'⟩)

lemma distance_le {b : ℝ} (h : ∀ x ∈ Ioo 0 T, delta P Q a x ≤ b) :
    distance P Q a T ≤ b := by
  apply csSup_le ((nonempty_Ioo.mpr N.time).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact h _ hx

end Pair

structure Bound (P Q : Branch) (a : ℝ → ℝ) (T ε s lam K L : ℝ) : Prop
    extends Pair P Q a T ε s lam K where
  strength : 0 < s
  grav : 0 < lam
  cube : ε^3 ≤ 1
  nonneg : 0 ≤ L
  limit : ∀ t ∈ Ioo 0 T, delta P Q a t ≤ L

end Binary

end ThreeBody.Release.Oblique
