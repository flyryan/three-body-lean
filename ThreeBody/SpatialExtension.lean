module

public import ThreeBody.SpatialInertial

/-! # Every admissible physical flight extends to one full record -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

/-- The relative position at every ordinary time and every collision is
fixed on the same interval. Its velocities are specified only off collisions. -/
structure Follows (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3)
    (z : ℝ → Phase) : Prop where
  run : Run M e z
  lives : D ⊆ lifetime M e z
  seen : ∀ t ∈ D, orbit M e z =ᶠ[𝓝 t] offset M f
  rate : ∀ t ∈ D, Sundman.ordinary (f t) → speed M e z t = change M f t

theorem Flight.follows (A : Flight M e D f) : ∃ z, Follows M e D f z := by
  obtain ⟨z,H,hd,hp,hr⟩ := A.relative.represented
  exact ⟨z,H,hd,hp,fun t ht h => hr t ht ((offset_ordinary _ _ _).mpr h)⟩

namespace Follows
variable (H : Follows M e D f z) (A : Flight M e D f)
include H

lemma position (ht : t ∈ D) : orbit M e z t = centered M (f t) :=
  (H.seen t ht).eq_of_nhds

include A

lemma eq : EqOn (path M e z (M.center (f 0)) (deriv (track M f) 0)) f D := by
  intro t ht
  rw [path,H.position ht,←A.line ht,restore]

lemma start_data (hx : f 0 = Q) (hv : HasDerivAt f V 0) (hc : Sundman.ordinary Q) :
    pos M (z 0) = centered M Q ∧ vel M (z 0) = centered M V ∧ Clear z 0 := by
  have h₀ : Sundman.ordinary (f 0) := by rwa [hx]
  have hp := H.position A.origin
  have hr := H.rate 0 A.origin h₀
  rw [H.run.starts.1,hx] at hp
  rw [H.run.starts.2,change,hv.deriv] at hr
  have h := (offset_ordinary M f 0).mpr h₀
  rw [offset,hx,←hp,(H.run.valid 0).ordinary] at h
  exact ⟨hp,hr,h⟩

lemma full_start (hx : f 0 = Q) (hv : HasDerivAt f V 0) :
    EqOn (path M e z (M.center Q) (M.center V)) f D := by
  have hh := H.eq A
  rw [hx,show deriv (track M f) 0 = M.center V from (M.center_deriv hv).deriv] at hh
  exact hh

end Follows

theorem Flight.energy (A : Flight M e D f) (hx : f 0 = Q) (hv : HasDerivAt f V 0)
    (hc : Sundman.ordinary Q) : M.energyOf Q V = e := by
  have h := ((A.laws 0 A.origin).regular (by rwa [hx])).1
  rwa [hx,hv.deriv] at h

theorem Start.longest (H : Start M Q V z) (hc : Sundman.ordinary Q)
    (A : Flight M e D f) (hx : f 0 = Q) (hv : HasDerivAt f V 0) :
    D ⊆ lifetime M (M.energyOf Q V) z ∧
      EqOn (path M (M.energyOf Q V) z (M.center Q) (M.center V)) f D := by
  rw [←A.energy hx hv hc] at A
  obtain ⟨w,W⟩ := A.follows
  obtain ⟨hp,hr,hs⟩ := W.start_data A hx hv hc
  have hh := H.independent (w := w) ⟨W.run,hs,hp,hr⟩
  rw [hh.domain,show path M (M.energyOf Q V) z (M.center Q) (M.center V) =
      path M (M.energyOf Q V) w (M.center Q) (M.center V) by
    funext t; rw [path,hh.relative,path]]
  exact ⟨W.lives,W.full_start A hx hv⟩

end ThreeBody.Space
