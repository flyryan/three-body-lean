module

public import ThreeBody.FlyClimb

/-! # The height and the binding estimate cannot fail at a first exit -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

structure Leaving (p : Phase) : Prop where
  above : 10000 ≤ height p
  up : 1/4 < drift p
  short : length p < 50
  bound : energy p < -1/30
  lifted : defect p = 1

lemma Leaving.loose_start {p : Phase} (h : Leaving p) : loose p :=
  ⟨by linarith only [h.up],by linarith only [h.short]⟩

lemma Leaving.valid {p : Phase} (h : Leaving p) : p ∈ domain := by
  have hs := sides (p := p) ⟨h.above,h.loose_start.2⟩
  have hh : 0 < height p/2 := by linarith only [h.above]
  exact ⟨hh.trans_le hs.1,hh.trans_le hs.2⟩

def room (p : Phase) := min (drift p-1/5) (100-length p)
lemma room_nonneg {p : Phase} : 0 ≤ room p ↔ loose p := by
  rw [room,le_min_iff,sub_nonneg,sub_nonneg]
  rfl

lemma room_cont : Continuous room := by
  have hd : Continuous drift := Complex.imCLM.continuous.comp
    (show Continuous speed by unfold speed; fun_prop)
  have hl : Continuous length := by unfold length root; fun_prop
  exact (hd.sub continuous_const).min (continuous_const.sub hl)

namespace Run
variable {z : ℝ → Phase} (H : Run z T) (G : Leaving (z 0))
include H G

theorem stay (ht : t ∈ Icc 0 T) : loose (z t) := by
  have hc : ContinuousOn (room ∘ z) (Icc 0 T) :=
    room_cont.comp_continuousOn H.cont
  rw [← room_nonneg]
  apply maintain hc (room_nonneg.mpr G.loose_start) _ t ht
  intro s hs h
  have hu (u : ℝ) (h' : u ∈ Icc 0 s) := room_nonneg.mp (h u h')
  have hi := Ico_subset_Icc_self hs
  have hh := H.clears hi hu G.above
  have ha := H.faster hi hu G.above G.up
  have hb := (tight hh ((H.energy_eq hi).trans_lt G.bound)
    ((H.defect_eq hi).trans G.lifted)).2
  have hm : 0 < room (z s) := lt_min (sub_pos.mpr ha) (sub_pos.mpr (by linarith))
  have hd : ContinuousAt (room ∘ z) s :=
    room_cont.continuousAt.comp (H.deriv hi).continuousAt
  exact (hd.eventually (le_mem_nhds hm)).filter_mono nhdsWithin_le_nhds

lemma higher (ht : t ∈ Icc 0 T) : height (z 0) ≤ height (z t) :=
  H.rises ht fun _ hi => H.stay G (Icc_subset_Icc_right ht.2 hi)

lemma far (ht : t ∈ Icc 0 T) : high (z t) :=
  ⟨G.above.trans (H.higher G ht),(H.stay G ht).2⟩

lemma bound_pair (ht : t ∈ Icc 0 T) :
    innerEnergy (z t) < -1/50 ∧ length (z t) < 50 :=
  tight (H.far G ht) ((H.energy_eq ht).trans_lt G.bound) ((H.defect_eq ht).trans G.lifted)

lemma confined (ht : t ∈ Icc 0 T) (hd : 0 < d) (hy : 200 < d*height (z 0)) :
    near d (z t) :=
  near_of_high hd (hy.trans_le (mul_le_mul_of_nonneg_left (H.higher G ht) hd.le)) (H.far G ht)

end Run

end ThreeBody.Release.Escape.Lift
