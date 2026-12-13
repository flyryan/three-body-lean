module

public import ThreeBody.ObliqueLocus

/-! # Angular impulse when the leading quadrupole torque vanishes -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma Band.weighted_cosine (N : Band P s K Tmax) (ht : t ∈ Ioo 0 P.T) :
    P.a t * (P.C t / P.ε) =
      (P.a t * (X P s t / P.ε) +
        P.H t / P.ε * (P.C t * P.H t + P.S t * (P.a t * P.u t))) / s := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  have hs := N.strength
  have he := N.small
  unfold X radial tangent
  field_simp
  ring

namespace Locus
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M v z r h : ℝ}
variable (B : Locus L p x s lam K Tmax M v z r h)
include B

lemma weighted_cosine : Tendsto (fun i => (p i).a (x i) * ((p i).C (x i)/(p i).ε))
    L (𝓝 (z*v)) := by
  have ht := (B.H_scaled B.inside).zero_mul_isBoundedUnder_le
    (g := fun i => (p i).C (x i) * (p i).H (x i) +
      (p i).S (x i) * ((p i).a (x i) * (p i).u (x i))) (by
      refine ⟨K+K,?_⟩
      change ∀ᶠ i in L, ‖(p i).C (x i) * (p i).H (x i) +
        (p i).S (x i) * ((p i).a (x i) * (p i).u (x i))‖ ≤ K+K
      filter_upwards [B.band,B.interior] with i N hx
      obtain ⟨hc,hs⟩ := N.on_circle (Ioo_subset_Ico_self hx)
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add (unit_left hc (N.spin_bound hx))
        (unit_left hs (N.au_bound hx))))
  have hh := ((B.radius_lim.mul (B.X_scaled B.inside)).add ht).div_const s
  have hs := B.strength
  rw [add_zero,show z*(s*v)/s=z*v by field_simp] at hh
  apply hh.congr'
  filter_upwards [B.band,B.interior] with i N hx
  exact (N.weighted_cosine hx).symm

lemma g_remainder :
    Tendsto (fun i => ((p i).g (x i) - 3*lam*(p i).C (x i) -
      3*lam*M/2 * (1 - 5*(p i).C (x i)^2) * (p i).a (x i) * (p i).ε) / (p i).ε)
      L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [B.band,B.interior,B.expansion _ (half_pos hδ)] with i N hx ha
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos N.small]
  exact ((div_le_iff₀ N.small).mpr (ha _ hx)).trans_lt (half_lt_self hδ)

lemma rescaled_drive :
    Tendsto (fun i => drive (p i) (x i) / (p i).ε) L
      (𝓝 (3*lam*v*z^2 + 3*lam*M/2*z^3)) := by
  have hg := ((((B.cos_lim.pow 2).const_mul 5).const_sub 1).const_mul
    (3*lam*M/2)).mul B.radius_lim
  have he := B.radius_lim.mul (B.g_remainder.add hg)
  have hu := ((he.add (B.weighted_cosine.const_mul (3*lam))).mul B.radius_lim).mul B.sin_lim
  have hv : (z * (0 + 3*lam*M/2 * (1-5*r^2) * z) + 3*lam*(z*v))*z*h =
      3*lam*v*z^2 + 3*lam*M/2*z^3 := by
    by_cases hz : z = 0
    · simp [hz]
    rw [(B.angle_eq hz).1,(B.angle_eq hz).2]
    ring
  rw [hv] at hu
  apply hu.congr'
  filter_upwards [B.band] with i N
  have := N.small
  unfold drive
  field_simp
  ring

end Locus

def discrepancy (P : Track) (s lam M v t : ℝ) :=
  P.H t / P.ε^4 - (3*lam*v * Power.second.clock s (P.u t) +
    3*lam*M/2 * Power.third.clock s (P.u t))

def discrepancyRate (P : Track) (s lam M v t : ℝ) :=
  drive P t / P.ε - (3*lam*v * rate P s 2 t + 3*lam*M/2 * rate P s 3 t)

namespace Layer
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M v : ℝ}
variable (A : Layer L p s lam K Tmax M v)
include A

lemma derivative_match (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => discrepancyRate (p i) s lam M v (x i)) L (𝓝 0) := by
  apply A.by_locus hx
  intro l z r h B
  have h₂ := (B.moment_lim (by decide : (2:ℕ) ≠ 0)).const_mul (3*lam*v)
  have h₃ := (B.moment_lim (by decide : (3:ℕ) ≠ 0)).const_mul (3*lam*M/2)
  have hd := B.rescaled_drive.sub (h₂.add h₃)
  rwa [sub_self] at hd

end Layer

end ThreeBody.Release.Oblique
