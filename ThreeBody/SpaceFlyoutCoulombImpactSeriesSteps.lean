module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesEnds

/-! # Explicit noncentral coefficient rules -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
lemma tilt_zero (m : Constants) (r : Rows) : r.tiltF m 0=0 := by
  norm_num [Rows.tiltF,offset]

lemma recoil_zero (m : Constants) (r : Rows) : r.recoilF m 0=0 := by
  norm_num [Rows.recoilF,offset]

lemma outer_zero (m : Constants) (r : Rows) : r.outerF m 0=0 := by
  norm_num [Rows.outerF,offset]

namespace Orbit
variable {m : Constants} {o : Initial} {v₀ : Rows} (j₀ : Orbit m o v₀)
include j₀

lemma h_step (hn : 0<n) :
    v₀.h n=(2*mid (v₀.coreF m) v₀.d n+2*mid (v₀.tiltF m) v₀.e n)/(n+2) := by
  have h₁ := j₀.hc n
  rw [ends _ _ hn,ends _ _ hn,j₀.zero_k,tilt_zero,j₀.d₀,j₀.e₀] at h₁
  apply (eq_div_iff (by positivity : (n:ℝ)+2≠0)).mpr
  linarith only [h₁]

lemma i_step (hn : 0<n) (hn' : n≠2) :
    v₀.i n=(mid (v₀.coreF m) v₀.f n+mid (v₀.tiltF m) v₀.g n+
      mid (v₀.recoilF m) v₀.d n+mid (v₀.outerF m) v₀.e n)/(n-2) := by
  have h₁ := j₀.ic n
  rw [ends _ _ hn,ends _ _ hn,ends _ _ hn,ends _ _ hn,
    j₀.zero_k,tilt_zero,recoil_zero,outer_zero,j₀.f₀,j₀.g₀,j₀.d₀,j₀.e₀] at h₁
  apply (eq_div_iff (sub_ne_zero.mpr (show (n:ℝ)≠2 by exact_mod_cast hn'))).mpr
  linarith only [h₁]

lemma j_step (hn : 0<n) (hn' : n≠6) :
    v₀.j n=(2*mid (v₀.recoilF m) v₀.f n+2*mid (v₀.outerF m) v₀.g n)/(n-6) := by
  have h₁ := j₀.jc n
  rw [ends _ _ hn,ends _ _ hn,recoil_zero,outer_zero,j₀.f₀,j₀.g₀] at h₁
  apply (eq_div_iff (sub_ne_zero.mpr (show (n:ℝ)≠6 by exact_mod_cast hn'))).mpr
  linarith only [h₁]

lemma d_step (n : ℕ) : v₀.d n=n*v₀.a n/2 := by
  linarith only [j₀.ac n]

lemma b_step (hn : 0<n) : v₀.b n=(v₀.e n+v₀.f n)/n := by
  rw [eq_div_iff (by positivity : (n:ℝ)≠0),mul_comm,j₀.bc n]

lemma c_step (hn : 0<n) : v₀.c n=2*v₀.g n/n := by
  rw [eq_div_iff (by positivity : (n:ℝ)≠0),mul_comm,j₀.cc n]

lemma e_step (hn : 0<n) : v₀.e n =
    (v₀.i n+v₀.coreF m n*o.z+mid (v₀.coreF m) v₀.b n+
        v₀.tiltF m n+mid (v₀.tiltF m) v₀.c n)/(n+1) := by
  have h₁ := j₀.ec n
  rw [ends _ _ hn,ends _ _ hn,j₀.zero_k,tilt_zero,j₀.b₀,j₀.c₀] at h₁
  apply (eq_div_iff (by positivity : (n:ℝ)+1≠0)).mpr
  linarith only [h₁]

lemma f_step (hn : 0<n) (hn' : n≠3) : v₀.f n =
    (v₀.i n+v₀.recoilF m n+mid (v₀.recoilF m) v₀.a n+
        v₀.outerF m n*o.z+mid (v₀.outerF m) v₀.b n)/(n-3) := by
  have h₁ := j₀.fc n
  rw [ends _ _ hn,ends _ _ hn,recoil_zero,outer_zero,j₀.a₀,j₀.b₀] at h₁
  apply (eq_div_iff (sub_ne_zero.mpr (show (n:ℝ)≠3 by exact_mod_cast hn'))).mpr
  linarith only [h₁]

lemma g_step (hn : 0<n) (hn' : n≠3) : v₀.g n =
    (v₀.j n+v₀.recoilF m n*o.z+mid (v₀.recoilF m) v₀.b n+
        v₀.outerF m n+mid (v₀.outerF m) v₀.c n)/(n-3) := by
  have h₁ := j₀.gc n
  rw [ends _ _ hn,ends _ _ hn,recoil_zero,outer_zero,j₀.b₀,j₀.c₀] at h₁
  apply (eq_div_iff (sub_ne_zero.mpr (show (n:ℝ)≠3 by exact_mod_cast hn'))).mpr
  linarith only [h₁]

end Orbit

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
