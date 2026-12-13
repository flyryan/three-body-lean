module

public import ThreeBody.ObliqueDirection

/-! # The two eccentricity components in the frame of the outer Jacobi vector -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

/-- The instantaneous components, scaled by s. -/
def radial (P : Track) (s t : ℝ) := s - P.H t ^ 2 / P.a t
def tangent (P : Track) (t : ℝ) := P.H t * P.u t

def X (P : Track) (s t : ℝ) := P.C t * radial P s t - P.S t * tangent P t
def Y (P : Track) (s t : ℝ) := P.S t * radial P s t + P.C t * tangent P t

def drift (P : Track) (s t : ℝ) :=
  P.u t ^ 2 + P.H t ^ 2 / P.a t ^ 2 - 2 * s * (1 / P.a t - 1)

def α (P : Track) (t : ℝ) := -2 * P.H t * P.g t * P.a t * P.S t
def β (P : Track) (t : ℝ) :=
  P.g t * P.a t * P.S t * (P.a t * P.u t) + P.H t * P.f t * P.a t

namespace Law
variable (N : Law P s)
include N

lemma radial_deriv (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (radial P s) (-(P.H t / P.a t^2) * tangent P t + P.ε^3 * α P t) t := by
  have h := (N.gap _ (Ioo_subset_Ico_self ht)).ne'
  have hd := (((N.dH t ht).pow 2).div (N.da t ht) h).const_sub s
  convert! hd using 1
  simp only [Pi.pow_apply]
  unfold tangent α
  field_simp
  ring

lemma tangent_deriv (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (tangent P) (P.H t / P.a t^2 * radial P s t + P.ε^3 * β P t) t := by
  have h := (N.gap _ (Ioo_subset_Ico_self ht)).ne'
  convert! (N.dH t ht).mul (N.du t ht) using 1
  unfold radial β
  field_simp
  ring

lemma X_deriv (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (X P s) (P.H t * P.j t * Y P s t +
      P.ε^3 * (P.C t * α P t - P.S t * β P t)) t := by
  have hd := ((N.dC t ht).mul (N.radial_deriv ht)).sub
    ((N.dS t ht).mul (N.tangent_deriv ht))
  convert! hd using 1
  unfold Y
  ring

lemma Y_deriv (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (Y P s) (-(P.H t * P.j t * X P s t) +
      P.ε^3 * (P.S t * α P t + P.C t * β P t)) t := by
  have hd := ((N.dS t ht).mul (N.radial_deriv ht)).add
    ((N.dC t ht).mul (N.tangent_deriv ht))
  convert! hd using 1
  unfold X
  ring

lemma drift_deriv (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (drift P s) (P.ε^3 * (2 * (P.f t * (P.a t * P.u t) +
      P.g t * P.S t * P.H t))) t := by
  have h := (N.gap _ (Ioo_subset_Ico_self ht)).ne'
  have hd := (((N.du t ht).pow 2).add (((N.dH t ht).pow 2).div
    ((N.da t ht).pow 2) (pow_ne_zero 2 h))).sub
      ((((hasDerivAt_const t (1:ℝ)).div (N.da t ht) h).sub_const 1).const_mul (2*s))
  convert! hd using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma inverse_radial (ht : t ∈ Ico 0 P.T) :
    radial P s t = P.C t * X P s t + P.S t * Y P s t := by
  unfold X Y
  linear_combination -(radial P s t) * N.circle t ht

end Law

namespace Near
variable (N : Near P s lam K Tmax c)
include N

lemma XY_cont : ContinuousOn (X P s) (Icc 0 P.T) ∧ ContinuousOn (Y P s) (Icc 0 P.T) := by
  obtain ⟨hu,hh,hc,hs,_⟩ := N.ordinary
  have hr : ContinuousOn (radial P s) (Icc 0 P.T) :=
    continuousOn_const.sub ((hh.pow 2).div N.ac (fun _ h => (N.closed_gap h).ne'))
  have hb : ContinuousOn (tangent P) (Icc 0 P.T) := hh.mul hu
  exact ⟨(hc.mul hr).sub (hs.mul hb),(hs.mul hr).add (hc.mul hb)⟩

lemma drift_cont : ContinuousOn (drift P s) (Icc 0 P.T) := by
  obtain ⟨hu,hh,_⟩ := N.ordinary
  exact ((hu.pow 2).add ((hh.pow 2).div (N.ac.pow 2)
    (fun _ h => pow_ne_zero 2 (N.closed_gap h).ne'))).sub
      (continuousOn_const.mul ((continuousOn_const.div N.ac
        (fun _ h => (N.closed_gap h).ne')).sub continuousOn_const))

end Near

end ThreeBody.Release.Oblique
