module

public import ThreeBody.ReleaseTime
public import ThreeBody.ReleaseTimer

/-! # Controlling displacement through the first instant of contact -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

theorem Contact.to_end (H : Contact M T q v) (ht : t ∈ Ico 0 T) :
    leastMass M * dist (q T) (q t) ^ 2 ≤ 2*(T-t)*(M.binding (q 0)*T) := by
  rw [dist_eq_norm]
  have hi : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto
    ((((end_tendsto H.time H.continuous).sub_const (q t)).norm.pow 2).const_mul (leastMass M))
    (((hi.sub_const t).const_mul 2).mul (hi.const_mul (M.binding (q 0))))
    (eventually_of_mem (Ioo_mem_nhdsLT ht.2) fun _ hu => H.displacement ht.1 hu.1 hu.2)

theorem Contact.end_lt (H : Contact M T q v) (hu : t ∈ Ico 0 T) {ε : ℝ} (he : 0 < ε)
    (hb : 2*(T-t)*(M.binding (q 0)*T) < leastMass M * ε^2) : dist (q T) (q t) < ε := by
  have hs := lt_of_mul_lt_mul_left ((H.to_end hu).trans_lt hb) (least_pos M).le
  exact lt_of_pow_lt_pow_left₀ 2 he.le hs

theorem binding_at (M : Masses) (h : triangle Q) : ContinuousAt M.binding Q := by
  obtain ⟨ha,hb,hc⟩ := Sundman.lengths (Sundman.ordinary_triangle M h)
  unfold Masses.binding
  have hq : ContinuousAt (fun X : Bodies E => X) Q := continuousAt_id
  exact ((continuousAt_const.div (hq.snd.fst.sub hq.fst).norm ha.ne').add
    (continuousAt_const.div (hq.snd.snd.sub hq.snd.fst).norm hb.ne')).add
      (continuousAt_const.div (hq.snd.snd.sub hq.fst).norm hc.ne')

variable [CompleteSpace E]

def EndOf (M : Masses) (Q Y : Bodies E) :=
  ∃ q v, q 0 = Q ∧ FirstContact M (horizon M Q) q v ∧ q (horizon M Q) = Y

lemma end_exists (M : Masses) (h : triangle Q) : ∃ Y, EndOf M Q Y := by
  obtain ⟨q,v,he,H⟩ := first_contact M h
  exact ⟨_,q,v,he,H,rfl⟩

open Classical in
def landing (M : Masses) (Q : Bodies E) :=
  if h : triangle Q then Classical.choose (end_exists M h) else Q

theorem landing_spec (M : Masses) (h : triangle Q) : EndOf M Q (landing M Q) := by
  rw [landing,dite_eq_left h]
  exact Classical.choose_spec (end_exists M h)

theorem FirstContact.end_eq (H : FirstContact M T q v) : landing M (q 0) = q T := by
  obtain ⟨p,w,he,G,hg⟩ := landing_spec M (H.rank 0 (left_mem_Ico.mpr H.time))
  obtain ⟨rfl,hp,_⟩ := G.unique H he
  exact hg.symm.trans (hp (right_mem_Icc.mpr G.time.le))

end ThreeBody.Release
