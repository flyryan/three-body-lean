module

public import ThreeBody.SpatialEnds

/-! # Physical initial data at a collision, independent of any lift -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

/-- Directed edge, spectator position, and center of mass are all read
from the position curve. v is the spectator velocity in the chosen frame. -/
structure Junction (M : Masses) (f : ℝ → Triple3) (Q : Triple3)
    (edge third : Triple3 → E) (y v d : E) : Prop where
  position : f 0 = Q
  center : HasDerivAt (track M f) y 0
  spectator : HasDerivAt (fun s => third (f s)) v 0
  ray : Tendsto (fun s => unitEdge (edge (f s))) (𝓝[≠] 0) (𝓝 d)

variable {v h : E} {edge third : Triple3 → E}

lemma Run.launch (H : Run M e z) (hp : orbit M e z 0 = centered M Q)
    (hr : HasDerivAt (fun s => third (orbit M e z s)) (v-y) 0)
    (hd : Tendsto (fun s => unitEdge (edge (orbit M e z s))) (𝓝[≠] 0) (𝓝 h))
    (he : ∀ a q, edge (shiftBy a q) = edge q)
    (hk : ∀ a q, third (shiftBy a q) = third q + a) :
    Junction M (path M e z (M.center Q) y) Q edge third y v h := by
  refine ⟨?_,H.free_center _ _ (at_zero _ _ _),?_,?_⟩
  · rw [path,zero_smul,add_zero,hp,restore]
  · have hv := hr.add (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add (M.center Q))
    rw [one_smul,sub_add_cancel] at hv
    simpa only [path,hk,Pi.add_apply] using! hv
  simpa only [path,he] using hd

lemma Match.path_eq (H : Match M e z w) (x y : E) : path M e z x y = path M e w x y := by
  funext t
  rw [path,H.relative,path]

lemma Follows.launch (H : Follows M e D f z) (A : Flight M e D f)
    (J : Junction M f Q edge third y v h)
    (he : ∀ a q, edge (shiftBy a q) = edge q)
    (hk : ∀ a q, third (shiftBy a q) = third q + a) :
    EqOn (path M e z (M.center Q) y) f D ∧ orbit M e z 0 = centered M Q ∧
    HasDerivAt (fun s => third (orbit M e z s)) (v-y) 0 ∧
    Tendsto (fun s => unitEdge (edge (orbit M e z s))) (𝓝[≠] 0) (𝓝 h) := by
  have hp := H.eq A
  rw [J.position,J.center.deriv] at hp
  refine ⟨hp,by rw [H.position A.origin,J.position],?_,?_⟩
  · apply (J.spectator.sub J.center).congr_of_eventuallyEq
    filter_upwards [A.isOpen.mem_nhds A.origin] with s hs
    change third (orbit M e z s) = third (f s) - M.center (f s)
    rw [H.position hs,eq_sub_iff_add_eq,←hk,restore]
  apply J.ray.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (A.isOpen.mem_nhds A.origin)] with s hs
  rw [H.position hs,←he (M.center (f s)) (centered M (f s)),restore]

end ThreeBody.Space
