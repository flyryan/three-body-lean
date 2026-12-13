module

public import ThreeBody.SpatialLine

/-! # Reduction of a physical flight to the centered law -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

def offset (M : Masses) (f : ℝ → Triple3) (t : ℝ) := centered M (f t)
def change (M : Masses) (f : ℝ → Triple3) (t : ℝ) := centered M (deriv f t)

lemma offset_ordinary (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    Sundman.ordinary (offset M f t) ↔ Sundman.ordinary (f t) := by
  simpa only [restore,offset] using (shift_ordinary (M.center (f t)) (centered M (f t))).symm

lemma offset_energy (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    M.energyOf (offset M f t) (change M f t) = M.energyOf (f t) (deriv f t) := by
  simpa only [restore,offset,change] using (shift_energy M (M.center (f t)) (M.center (deriv f t))
    (centered M (f t)) (centered M (deriv f t))).symm

lemma offset_accel (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    centered M (M.accel (f t)) = M.accel (offset M f t) := by
  rw [centered_id (M.center_accel _)]
  simpa only [restore,offset] using shift_accel M (M.center (f t)) (centered M (f t))

lemma offset_nonzero (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    M.spread (offset M f t) = M.spread (f t) := by
  simpa only [restore,offset] using (shift_spread M (M.center (f t)) (centered M (f t))).symm

lemma offset_cont (G : Physical M e f t) : ContinuousAt (offset M f) t := by
  have h := G.center.continuousAt
  exact G.cont.sub (h.prodMk_nhds (h.prodMk_nhds h))

theorem Physical.law (G : Physical M e f t) : Law M e (offset M f) (change M f) t := by
  refine ⟨by rw [offset_nonzero]; exact G.apart,center_zero M _,offset_cont G,?_,?_,?_,?_,?_⟩
  · exact G.isolated.mono (fun s h => (offset_ordinary M f s).mpr h)
  · intro hc
    obtain ⟨he,hv,ha⟩ := G.regular ((offset_ordinary _ _ _).mp hc)
    refine ⟨center_zero M _,by rw [offset_energy,he],centered_deriv M hv.hasDerivAt,?_⟩
    rw [←offset_accel]
    exact centered_deriv M ha
  · intro he
    have hh : (f t).1 = (f t).2.1 := sub_left_inj.mp he
    obtain ⟨hd,d,_,hl⟩ := G.first hh
    refine ⟨hd.sub G.center,d,?_⟩
    simpa only [offset,centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right] using hl
  · intro he
    have hh : (f t).2.1 = (f t).2.2 := sub_left_inj.mp he
    obtain ⟨hd,d,_,hl⟩ := G.second hh
    refine ⟨hd.sub G.center,d,?_⟩
    simpa only [offset,centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right] using hl
  · intro he
    have hh : (f t).2.2 = (f t).1 := sub_left_inj.mp he
    obtain ⟨hd,d,_,hl⟩ := G.last hh
    refine ⟨hd.sub G.center,d,?_⟩
    simpa only [offset,centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right] using hl

theorem Flight.relative (A : Flight M e D f) : Motion M e D (offset M f) (change M f) :=
  ⟨A.isOpen,A.interval,A.origin,fun _ ht => (A.laws _ ht).law⟩

end ThreeBody.Space
