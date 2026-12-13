module

public import ThreeBody.EdgeExtend
public import ThreeBody.SupportClock

/-! # Passing the comparison form to the limiting fall -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

open Sundman

def instant (F : Gaps) (z : Bundle E) :=
  (decodeR z.2).Q (F.project z.1.1).1 (F.project z.1.1).2

def virial (F : Gaps) (z : Bundle E) :=
  ⟪(F.project z.1.1).1,(F.project z.1.2).1⟫ + ⟪(F.project z.1.1).2,(F.project z.1.2).2⟫

lemma instant_cont (F : Gaps) : Continuous (instant (E := E) F) := by
  have hf : Continuous (F.project (E := E)) :=
    continuous_iff_continuousAt.mpr fun _ => (project_smooth _ _).continuousAt
  unfold instant decodeR Form.Q
  fun_prop

lemma virial_cont (F : Gaps) : Continuous (virial (E := E) F) := by
  have hf : Continuous (F.project (E := E)) :=
    continuous_iff_continuousAt.mpr fun _ => (project_smooth _ _).continuousAt
  unfold virial
  fun_prop

namespace Approach
variable [L.NeBot] (D : Approach M h Q T s L) {p : Bundle E}

lemma match_radial (hf : M.Represents F) (ht : 0 ≤ t)
    (hl : Tendsto (fun i => D.path F i t) L (𝓝 p)) (he : t < T) :
    instant F p = virial F p := by
  have ha := (instant_cont F).continuousAt.tendsto.comp hl
  have hb := (virial_cont F).continuousAt.tendsto.comp hl
  apply tendsto_nhds_unique_of_eventuallyEq ha hb
  filter_upwards [D.stop.eventually (lt_mem_nhds he)] with i hi
  simp only [Function.comp_apply,path,record_at _ _ _ _ ht]
  exact ((D.motion i).toContact.arc hf).radial_form ⟨ht,hi⟩

lemma comparison_bounds (hf : M.Represents F) (ht : 0 ≤ t)
    (hl : Tendsto (fun i => D.path F i t) L (𝓝 p)) (he : t < T) (x y : E) :
    -(‖x‖^2+‖y‖^2)/(T-t) ≤ (decodeR p.2).Q x y ∧ (decodeR p.2).Q x y ≤ 0 := by
  have hc : Continuous (fun u : Triple => (decodeR u).Q x y) := by
    unfold decodeR Form.Q
    fun_prop
  have hh := hc.continuousAt.tendsto.comp hl.snd_nhds
  have ha : ∀ᶠ i in L,
      -(‖x‖^2+‖y‖^2)/(D.time i-t) ≤ (decodeR (D.path F i t).2).Q x y ∧
        (decodeR (D.path F i t).2).Q x y ≤ 0 := by
    filter_upwards [D.stop.eventually (lt_mem_nhds he)] with i hi
    rw [path,record_at _ _ _ _ ht]
    exact form_sandwich (D.motion i).toContact hf ⟨ht,hi⟩ x y
  exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.div (D.stop.sub_const t)
    (sub_pos.mpr he).ne') hh (ha.mono fun _ h => h.1),le_of_tendsto hh (ha.mono fun _ h => h.2)⟩

end Approach

end Edge

end ThreeBody.Release
