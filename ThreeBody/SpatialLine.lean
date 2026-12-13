module

public import ThreeBody.SpatialDrift

/-! # The inertial motion of the center follows from Newton and differentiability -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

def track (M : Masses) (f : ℝ → Triple3) (t : ℝ) := M.center (f t)

namespace Flight
variable (A : Flight M e D f)
include A

lemma near (ht : t ∈ D) : ∀ᶠ s in 𝓝 t, Physical M e f s :=
  eventually_of_mem (A.isOpen.mem_nhds ht) A.laws

lemma center_speed (ht : t ∈ D) (h : Sundman.ordinary (f t)) :
    deriv (track M f) t = M.center (deriv f t) :=
  (M.center_deriv ((A.laws t ht).regular h).2.1.hasDerivAt).deriv

lemma free (ht : t ∈ D) (h : Sundman.ordinary (f t)) : HasDerivAt (deriv (track M f)) 0 t := by
  have hd := M.center_deriv ((A.laws t ht).regular h).2.2
  rw [M.center_accel] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [A.isOpen.mem_nhds ht,Sundman.ordinary_near (A.laws _ ht).cont h] with u hu hc
  exact A.center_speed hu hc

theorem no_impulse (ht : t ∈ D) : HasDerivAt (deriv (track M f)) 0 t := by
  apply bridge (c := track M f) (A.laws _ ht).center
  filter_upwards [(A.laws t ht).isolated,mem_nhdsWithin_of_mem_nhds
    (A.isOpen.mem_nhds ht)] with u hc hu
  exact ⟨(A.laws u hu).center,A.free hu hc⟩

theorem drift (ht : t ∈ D) (hu : u ∈ D) : deriv (track M f) t = deriv (track M f) u :=
  on_interval A.isOpen A.interval (fun _ hs => A.no_impulse hs) ht hu

theorem line (ht : t ∈ D) :
    M.center (f t) = M.center (f 0) + t • deriv (track M f) 0 := by
  have h (s : ℝ) (hs : s ∈ D) :
      HasDerivAt (fun v => track M f v - v • deriv (track M f) 0) 0 s := by
    simpa only [A.drift hs A.origin,sub_self] using drift_deriv (c := track M f)
      (A.laws s hs).center (deriv (track M f) 0)
  have hh := on_interval A.isOpen A.interval h ht A.origin
  rw [zero_smul,sub_zero] at hh
  exact sub_eq_iff_eq_add.mp hh

end Flight

end ThreeBody.Space
