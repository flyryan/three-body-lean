module

public import ThreeBody.SpatialMagicFifth

/-! # From the scalar equation to physical launches at the same energy and collision time -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}

open Ambiguous
open Ejection.Line (pt)
variable {q p' u' v' : ℝ}


namespace Magic

/-- An ordinary launch reaches the prescribed collision before any
other one. The velocity of the third body relative to the pair is
radial at contact, while the pair's ray has squared cosine one third. -/
abbrev Arrival (M : Masses) (e a t : ℝ) (P V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) :=
  Fork.Actual M e t (point M) (a • point M) ray P V D f

lemma data (j : Arrival M e a t P V D f) :
    inertiaAt M f t=1 ∧ deriv (inertiaAt M f) t=2*a ∧
    aspect (jacobi M f t) ray=0 ∧ spinSquare M P V=0 := by
  have hv := j.sight.speed_id j.maximal
  rw [j.sight.inertia,j.sight.expansion,j.place,j.rate,norm_smul,real_inner_smul_right,
    real_inner_self_eq_norm_sq,Real.norm_eq_abs] at hv
  simp only [mul_pow,sq_abs] at hv
  refine ⟨by rw [j.sight.inertia,j.place,unit_size],?_,by rw [j.place,zero],by linarith only [hv]⟩
  have hx := j.sight.expansion
  rw [dilationAt,j.place,j.rate,expansion_rate] at hx
  linarith only [hx]

lemma jet (h : Twins r s v q M N) (hz : test r=0)
    (j : Arrival M e a t P V D f) (k : Arrival N e a t Q W F g) :
    Jet 16 (inertiaAt M f) t (inertiaAt N g) t := by
  obtain ⟨hs,ht⟩ := h.through_eight e a
  have hn := (ninth_zero M a).trans (ninth_zero N a).symm
  exact (Fork.compare_sixteen j k (h.code₁.trans h.code₂.symm) hs ht hn).mpr
    ⟨h.fourth,h.fifteenth a,h.agree hz a⟩

structure Joined (M N : Masses) (e a t : ℝ) (P V Q W : Triple3)
    (D F : Set ℝ) (f g : ℝ → Triple3) : Prop where
  one : Arrival M e a t P V D f
  two : Arrival N e a t Q W F g
  gravity : M.G=1 ∧ N.G=1
  unequal : M.m₂>M.m₃ ∧ N.m₂>N.m₃
  different : ratioOf N < ratioOf M
  spin : spinSquare M P V=0 ∧ spinSquare N Q W=0
  same : Jet 16 (inertiaAt M f) t (inertiaAt N g) t
  distinct : ¬SameOrbit M N P V Q W D F f g
  ambiguity : ¬DeterminesAt 16 M P V D f t

theorem Twins.launch (h : Twins r s v q M N) (hz : test r=0) (e a : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g, Joined M N e a t P V Q W D F f g := by
  filter_upwards [Fork.actual M e (apart M) (a • point M) ray_unit,
    Fork.actual N e (apart N) (a • point N) ray_unit] with t hu hw
  obtain ⟨P,V,D,f,j⟩ := hu
  obtain ⟨Q,W,F,g,k⟩ := hw
  have hd : ¬SameOrbit M N P V Q W D F f g := fun ho =>
    h.different.ne (same_ratio j.sight k.sight ho).symm
  have hj := jet h hz j k
  exact ⟨P,V,Q,W,D,F,f,g,j,k,⟨h.gravity₁,h.gravity₂⟩,⟨h.unequal₁,h.unequal₂⟩,
    h.different,⟨(data j).2.2.2,(data k).2.2.2⟩,hj,hd,
    fun hh => hd ((hh k.maximal).mp ⟨k.sight.here,hj⟩)⟩

theorem any_energy : ∃ M N : Masses, ∀ e a : ℝ,
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g, Joined M N e a t P V Q W D F f g := by
  obtain ⟨r,s,v,q,h,_,hz⟩ := curve_zero
  obtain ⟨M,N,hm⟩ := h.masses
  exact ⟨M,N,hm.launch hz⟩

end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
