module

public import ThreeBody.ObliqueUniform

/-! # A clock for the weighted angular impulse -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def Q (P : Track) (s t : ℝ) := P.a t * (1 + P.u t ^ 2 / (2*s))

def bending (P : Track) (s t : ℝ) :=
  radial P s t + P.ε^3 * P.f t * P.a t ^ 3

def rate (P : Track) (s : ℝ) (n : ℕ) (t : ℝ) :=
  bending P s t * P.a t ^ n / (s * Q P s t ^ (n+2))

def drive (P : Track) (t : ℝ) := P.g t * P.a t ^ 2 * P.S t

namespace Near
variable (N : Near P s lam K Tmax c)
include N

lemma Q_eq (ht : t ∈ Ioo 0 P.T) :
    Q P s t = (s + radial P s t + P.a t * drift P s t) / (2*s) := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  have hs := N.strength
  unfold Q radial drift
  field_simp
  ring

lemma along {n : ℕ} (B : Power.Kernel n) (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (fun z => B.clock s (P.u z)) (rate P s n t) t := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  have hs := N.strength
  have hd := (B.clock_deriv hs (P.u t)).comp t (N.du _ ht)
  convert! hd using 1
  unfold rate Q bending radial
  rw [mul_pow, pow_add (P.a t) n 2]
  field_simp

lemma difference (m : ℝ) :
    ∃ x ∈ Ioo 0 P.T,
      P.H P.T / P.ε^3 - m * Power.second.clock s (P.u P.T) =
        (drive P x - m * rate P s 2 x) * P.T := by
  let y := fun z => P.H z / P.ε^3 - m * Power.second.clock s (P.u z)
  have hc : ContinuousOn y (Icc 0 P.T) :=
    (N.ordinary.2.1.div_const _).sub
      (continuousOn_const.mul ((Power.second.clock_cont N.strength).comp_continuousOn
        N.ordinary.1))
  have hd : ∀ x ∈ Ioo 0 P.T, HasDerivAt y (drive P x - m * rate P s 2 x) x := by
    intro x hx
    have he := N.small
    convert! ((N.dH x hx).div_const (P.ε^3)).sub ((N.along Power.second hx).const_mul m)
      using 1
    unfold drive
    field_simp
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope y
    (fun z => drive P z - m * rate P s 2 z) N.time hc hd
  rw [show y 0 = 0 by simp [y,N.zero,N.rest,Power.Kernel.clock_zero],sub_zero,
    sub_zero,eq_div_iff N.time.ne'] at he
  exact ⟨x,hx,he.symm⟩

end Near

/-- A single mean value site for each track, with no conditions on indices outside
the eventual good set. -/
lemma select_points {ι : Type*} {L : Filter ι} {p : ι → Track} {R : ι → ℝ → Prop}
    (h : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T, R i t) :
    ∃ x : ι → ℝ, (∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) ∧ ∀ᶠ i in L, R i (x i) := by
  classical
  let x (i : ι) := if hi : ∃ t ∈ Ioo 0 (p i).T, R i t then hi.choose else 0
  have hh : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T ∧ R i (x i) := by
    filter_upwards [h] with i hi
    unfold x
    rw [dite_eq_left hi]
    exact hi.choose_spec
  exact ⟨x,hh.mono (fun _ h => h.1),hh.mono (fun _ h => h.2)⟩

end ThreeBody.Release.Oblique
