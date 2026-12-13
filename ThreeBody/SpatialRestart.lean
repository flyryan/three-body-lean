module

public import ThreeBody.SpatialSupport

/-! # Moving the initial time to any ordinary state or any collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

def focus (M : Masses) (e : ℝ) (z : ℝ → Phase) (t : ℝ) :=
  fun s => z (inverse M e z t+s)

/-- The position record with its origin of physical time placed at a. -/
def record (M : Masses) (e : ℝ) (z : ℝ → Phase) (a t : ℝ) :=
  orbit M e z (t-a)

def rates (M : Masses) (e : ℝ) (z : ℝ → Phase) (a t : ℝ) :=
  speed M e z (t-a)

namespace Run
variable (H : Run M e z)
include H

lemma focused (t : ℝ) : Run M e (focus M e z t) := H.shift _

lemma focus_at (ht : t ∈ lifetime M e z) :
    pos M (focus M e z t 0) = orbit M e z t ∧ vel M (focus M e z t 0) = speed M e z t := by
  rw [focus,add_zero,(H.near ht).eq_of_nhds,place,speed]
  exact ⟨rfl,rfl⟩

lemma live_shift (s t : ℝ) :
    t ∈ lifetime M e (fun r => z (s+r)) ↔ clock M e z s + t ∈ lifetime M e z := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨s+u,by rw [H.elapsed,add_sub_cancel]⟩
  rintro ⟨u,hu⟩
  exact ⟨u-s,by rw [H.elapsed,add_sub_cancel,hu,add_sub_cancel_left]⟩

lemma read_shift (s t : ℝ) :
    orbit M e (fun r => z (s+r)) t = orbit M e z (clock M e z s + t) := by
  by_cases ht : t ∈ lifetime M e (fun r => z (s+r))
  · obtain ⟨u,rfl⟩ := ht
    rw [(H.shift s).point u,H.elapsed,add_sub_cancel,H.point]
  rw [orbit,ite_eq_right ht,orbit,ite_eq_right (mt (H.live_shift s t).mpr ht)]

lemma restart (ht : t ∈ lifetime M e z) (s : ℝ) :
    orbit M e (focus M e z t) s = orbit M e z (t+s) := by
  simpa only [H.forth ht] using! H.read_shift (inverse M e z t) s

lemma recenter (ht : t-a ∈ lifetime M e z) :
    record M e (focus M e z (t-a)) t = record M e z a := by
  funext u
  rw [record,record,H.restart ht]
  congr 1
  ring

lemma record_cont (a : ℝ) : Continuous (record M e z a) :=
  H.all_cont.comp (continuous_id.sub continuous_const)

lemma record_acts (hc : Sundman.ordinary (record M e z a t)) :
    HasDerivAt (record M e z a) (rates M e z a t) t ∧
    HasDerivAt (rates M e z a) (M.accel (record M e z a t)) t :=
  let h := H.acts (live_of_ordinary hc) hc
  ⟨h.1.comp_sub_const t a,h.2.comp_sub_const t a⟩

theorem coincide (I : Run M e w)
    (hc : Sundman.ordinary (record M e z a t))
    (hx : record M e z a t = record M e w b t) (hv : rates M e z a t = rates M e w b t) :
    record M e z a = record M e w b := by
  have hi := live_of_ordinary hc
  have hi' := live_of_ordinary (show Sundman.ordinary (record M e w b t) by rwa [←hx])
  have hh := H.focus_at hi
  have hk := I.focus_at hi'
  have hs := (H.focused _).determined (I.focused _)
    (show Clear (focus M e z (t-a)) 0 from
      ((H.focused _).valid 0).ordinary.mp (by rw [hh.1]; exact hc))
    (hh.1.trans (hx.trans hk.1.symm)) (hh.2.trans (hv.trans hk.2.symm))
  rw [← H.recenter hi,← I.recenter hi']
  funext u
  rw [record,hs.relative,record]

end Run

end ThreeBody.Space
