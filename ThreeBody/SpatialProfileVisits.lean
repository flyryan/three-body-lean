module

public import ThreeBody.SpatialProfileBounds

/-! # The complete set of physical times below the moving threshold -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
variable {p d e : ℝ} {f : ℝ → Triple3}
def visits (b : ℝ) (f : ℝ → Triple3) := {t | 0 ≤ t ∧ lengthAt f t ≤ target b f}

lemma closed (G : Sweep p k) (b : ℝ) : IsClosed (visits b G.f) := by
  have hc : ContinuousOn (lengthAt G.f) (Ici 0) :=
    fun _ ht => (G.trial.leg.length_cont ht).continuousWithinAt
  exact isClosed_Ici.isClosed_le hc (continuousOn_const (c:=target b G.f))

def Inner (a b d δ : ℝ) (f : ℝ → Triple3) :=
  ∀ t ≥ 0, √δ*t ∈ Icc (start a d) (finish a d) →
    ∃ s ∈ Icc t (t+10), lengthAt f s < target b f

def Outer (a b e δ : ℝ) (f : ℝ → Triple3) :=
  ∀ t ∈ visits b f, √δ*t ∈ Icc (start a e) (finish a e)

variable (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun n : ℕ => F.date n/((n:ℝ)+1)) atTop (𝓝 P))
include hf

lemma bands (g : Laws H c) (hp : 0 < P)
    (hd : 0 < d) (hd' : d < b) (he : b < e) (he' : e < 1) :
    ∀ᶠ k in 𝓝[>] H.tuned, ∀ G : Sweep (φ k) k,
      Inner (c*P^2) b d (k-H.tuned) G.f ∧ Outer (c*P^2) b e (k-H.tuned) G.f := by
  have hh := hd.trans hd'
  have hc := g.positive
  filter_upwards [inside F hf g hp hd hd',no_outside F hf g hp hh he,self_mem_nhdsWithin]
    with k hi ho hk G
  have hk' : 0 < k-H.tuned := sub_pos.mpr hk
  refine ⟨fun t ht hu => hi G t ht ((segment (by positivity) hd
    (hd'.trans (he.trans he')) hk' ht).mpr hu),?_⟩
  intro t ht
  exact (segment (by positivity) (hh.trans he) he' hk' ht.1).mp (ho G t ht.1 ht.2).le

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
