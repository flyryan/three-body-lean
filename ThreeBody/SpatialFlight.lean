module

public import ThreeBody.SpatialTrace

/-! # A definition in physical positions alone, in an arbitrary inertial frame -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

/-- No impulse on the remaining body. The directed separation has one unit
limit from both sides. Normalizing the zero vector returns the zero vector. -/
def Crossing (edge third : ℝ → E) (t : ℝ) : Prop :=
  DifferentiableAt ℝ third t ∧
    ∃ d, ‖d‖ = 1 ∧ Tendsto (fun s => unitEdge (edge s)) (𝓝[≠] t) (𝓝 d)

/-- Local laws for a position curve, with internal energy e. At a binary
collision require differentiability of the center and the outside body,
and a common limiting direction. No lift, time change, speed at contact,
or assumption of an isolated collision occurs here. -/
structure Physical (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) : Prop where
  apart : 0 < M.spread (f t)
  cont : ContinuousAt f t
  center : DifferentiableAt ℝ (fun s => M.center (f s)) t
  regular : Sundman.ordinary (f t) →
    M.energyOf (f t) (deriv f t) = e ∧
    DifferentiableAt ℝ f t ∧ HasDerivAt (deriv f) (M.accel (f t)) t
  first : (f t).1 = (f t).2.1 →
    Crossing (fun s => (f s).2.1 - (f s).1) (fun s => (f s).2.2) t
  second : (f t).2.1 = (f t).2.2 →
    Crossing (fun s => (f s).2.2 - (f s).2.1) (fun s => (f s).1) t
  last : (f t).2.2 = (f t).1 →
    Crossing (fun s => (f s).1 - (f s).2.2) (fun s => (f s).2.1) t

structure Flight (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  isOpen : IsOpen D
  interval : IsPreconnected D
  origin : 0 ∈ D
  laws : ∀ t ∈ D, Physical M e f t

lemma crossing_isolated {h k : ℝ → E} (hc : ContinuousAt h t)
    (hp : h t = 0 → Crossing h k t) : ∀ᶠ s in 𝓝[≠] t, h s ≠ 0 := by
  by_cases hz : h t = 0
  · obtain ⟨_,d,hd,hl⟩ := hp hz
    have hn : d ≠ 0 := fun he => by simp [he] at hd
    filter_upwards [hl.eventually_ne hn] with s hs he
    exact hs (by simp [he,unitEdge])
  exact (hc.eventually_ne hz).filter_mono nhdsWithin_le_nhds

lemma ordinary_edges (q : Triple3) : Sundman.ordinary q ↔
    q.2.1 - q.1 ≠ 0 ∧ q.2.2 - q.2.1 ≠ 0 ∧ q.1 - q.2.2 ≠ 0 := by
  have he : leftGap q + rightGap q = -(q.1-q.2.2) := by unfold leftGap rightGap; abel
  rw [Sundman.ordinary,Gaps.regular,he,norm_neg]
  simp only [norm_pos_iff,leftGap,rightGap]

lemma Physical.isolated (G : Physical M e f t) :
    ∀ᶠ s in 𝓝[≠] t, Sundman.ordinary (f s) := by
  have h₁ := crossing_isolated (G.cont.snd.fst.sub G.cont.fst)
    (fun h => G.first (sub_eq_zero.mp h).symm)
  have h₂ := crossing_isolated (G.cont.snd.snd.sub G.cont.snd.fst)
    (fun h => G.second (sub_eq_zero.mp h).symm)
  have h₃ := crossing_isolated (G.cont.fst.sub G.cont.snd.snd)
    (fun h => G.last (sub_eq_zero.mp h).symm)
  filter_upwards [h₁,h₂,h₃] with s ha hb hc
  exact (ordinary_edges _).mpr ⟨ha,hb,hc⟩

end ThreeBody.Space
