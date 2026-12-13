module

public import ThreeBody.SpatialTaylor
public import ThreeBody.SpaceCertComplete

/-! # One convergent real series, with a tail bound, for the full solution -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {v w₁ : ℝ → Sphere} {u b d : ℝ} {B A : Sphere}

def diskPath (M : Masses) (e : ℝ) (z : ℝ → Phase) (u : ℝ) :=
  globe M e z (expanded (width M e) u)

def terms (M : Masses) (e : ℝ) (p : Phase) :=
  coeffs M e (pack p 0)

lemma terms_initial (M : Masses) (e : ℝ) (p : Phase) :
    terms M e p 0 = pack p 0 := seriesTerm_zero M e (width M e) (pack p 0)

lemma terms_next (M : Masses) (e : ℝ) (p : Phase) (m : ℕ) :
    ((m:ℝ)+1) • terms M e p (m+1) =
      ((m-1:ℕ):ℝ) • terms M e p (m-1) + width M e • sampleField M e (terms M e p) m :=
  seriesTerm_rec M e (width M e) (pack p 0) m

namespace Run
variable (H : Run M e z)
include H

theorem series : DiskData (diskPath M e z) (terms M e (z 0)) := by
  obtain ⟨F,hf,hb,hc,he⟩ := full_disk M e (globe M e z) H.globe_deriv (globe_bound _ _ _)
  rw [H.globe_zero] at hc
  refine ⟨bound_decode hc hf hb,fun _ hu => sum_decode hc hf hu (he _ hu),
    fun _ _ => globe_positive _ _ _ _,fun _ _ => globe_bound _ _ _ _,?_⟩
  intro a ha b hb' h
  exact H.globe_strict (expanded_strict (width_pos M e) ha hb' h)

theorem certified_tail (hu : |u| < 1) (N : ℕ) :
    ‖diskPath M e z u - partialState (terms M e (z 0)) u N‖ ≤ 3 * |u|^N / (1-|u|) :=
  H.series.tail le_rfl hu N

theorem disk_positions (u : ℝ) :
    projected M (diskPath M e z u) = orbit M e z (stamp (diskPath M e z u)) :=
  H.globe_positions _

theorem disk_velocities (u : ℝ) :
    vel M (unpack (diskPath M e z u)) = speed M e z (stamp (diskPath M e z u)) :=
  H.globe_velocities _

theorem disk_range :
    (fun u => stamp (diskPath M e z u)) '' Ioo (-1) 1 = lifetime M e z := by
  rw [←H.globe_range]
  ext t
  constructor
  · rintro ⟨u,_,rfl⟩
    exact ⟨expanded (width M e) u,rfl⟩
  rintro ⟨s,rfl⟩
  refine ⟨compressed (width M e) s,abs_lt.mp (compressed_inside _ _),?_⟩
  simp only [diskPath,expanded_compressed (width_pos M e)]

theorem disk_at (ht : T ∈ lifetime M e z) :
    ∃! u : ℝ, |u| < 1 ∧ stamp (diskPath M e z u) = T := by
  rw [←H.disk_range] at ht
  obtain ⟨u,hu,rfl⟩ := ht
  exact ⟨u,⟨abs_lt.mpr hu,rfl⟩,fun _ h => H.series.clock.injOn (abs_lt.mp h.1) hu h.2⟩

end Run

end ThreeBody.Space
