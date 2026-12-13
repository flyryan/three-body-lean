module

public import ThreeBody.SpatialAll
public import ThreeBody.SpaceCertificate

/-! # One bounded polynomial motion for the entire physical lifetime -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {v w₁ : ℝ → Sphere} {u b d : ℝ} {B A : Sphere}

def globe (M : Masses) (e : ℝ) (z : ℝ → Phase) : ℝ → Sphere :=
  curve M e z ∘ access M e z

def unpack (v : Sphere) := v.2.2⁻¹ • v.1

lemma unpack_packed (p : Phase) (t : ℝ) : unpack (pack p t) = p := pack_phase p t

lemma globe_eval (M : Masses) (e : ℝ) (z : ℝ → Phase) (s : ℝ) :
    globe M e z s = pack (z (access M e z s)) (clock M e z (access M e z s)) := rfl

lemma globe_positive (M : Masses) (e : ℝ) (z : ℝ → Phase) (s : ℝ) :
    0 < (globe M e z s).2.2 := height_pos _ _

lemma globe_bound (M : Masses) (e : ℝ) (z : ℝ → Phase) (s : ℝ) :
    ‖globe M e z s‖ ≤ 1 := pack_norm _ _

lemma globe_time (M : Masses) (e : ℝ) (z : ℝ → Phase) (s : ℝ) :
    stamp (globe M e z s) = clock M e z (access M e z s) := stamp_packed _ _

namespace Run
variable (H : Run M e z)
include H

lemma globe_zero : globe M e z 0 = pack (z 0) 0 := by
  rw [globe_eval,H.access_zero,clock_zero]

theorem globe_deriv (s : ℝ) :
    HasDerivAt (globe M e z) (sphereField M e (globe M e z s)) s := by
  have hd := (H.curve_deriv _).scomp s (H.access_deriv s)
  rw [inv_smul_smul₀ (H.reading_pos _).ne'] at hd
  exact hd

theorem globe_strict : StrictMono (fun s => stamp (globe M e z s)) := by
  simpa only [globe_time,Function.comp_def] using! H.increasing.comp H.access_strict

theorem globe_range : range (fun s => stamp (globe M e z s)) = lifetime M e z := by
  ext t
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,(globe_time _ _ _ _).symm⟩
  rintro ⟨u,rfl⟩
  exact ⟨meter M e z u,by dsimp only; rw [globe_time,H.access_meter]⟩

theorem globe_positions (s : ℝ) :
    projected M (globe M e z s) = orbit M e z (stamp (globe M e z s)) := by
  rw [globe_time,H.point,globe_eval,projected_packed]

theorem globe_velocities (s : ℝ) :
    vel M (unpack (globe M e z s)) = speed M e z (stamp (globe M e z s)) := by
  rw [globe_time,speed,H.back,globe_eval,unpack_packed]

end Run

end ThreeBody.Space
