module

public import ThreeBody.FlightWindow

/-! # Comparing a direct arc with another arc traversed out and back -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


/-- On the return leg the radial velocity of the comparison arc changes sign. -/
def returning (D : Euler ι) (P Q : Path E) (T S t : ℝ) :=
  -4*Q.radial (T-t)+6*Q.h D S*(T-t) - 3*P.radial t + 6*P.h D T*t -
    (P.tensor t).Q (Q.x (T-t)) (Q.y (T-t))

def returnLoss (D : Euler ι) (P Q : Path E) (T t : ℝ) :=
  D.defect (P.x t) (P.y t) (Q.x (T-t)) (Q.y (T-t)) +
    (‖(P.tensor t).X (Q.x (T-t)) (Q.y (T-t)) - (-Q.v (T-t))‖^2 +
    ‖(P.tensor t).Y (Q.x (T-t)) (Q.y (T-t)) - (-Q.w (T-t))‖^2)

namespace Flight
variable (H : Flight D T P) (G : Flight D S Q) (hT : T = 2*S)
include H G hT

lemma returning_deriv (ht : t ∈ Ioo S T) :
    HasDerivAt (returning D P Q T S) (returnLoss D P Q T t) t := by
  have hp : t ∈ Ioo 0 T := ⟨G.time.trans ht.1,ht.2⟩
  have hq : T-t ∈ Ioo 0 S := ⟨sub_pos.mpr ht.2,by linarith only [hT,ht.1]⟩
  have hm : HasDerivAt (fun s => T-s) (-1) t := (hasDerivAt_id' t).const_sub T
  have hx : HasDerivAt (fun s => Q.x (T-s)) (-Q.v (T-t)) t := by
    simpa only [Function.comp_def,neg_smul,one_smul] using! (G.flow _ hq).dx.scomp t hm
  have hy : HasDerivAt (fun s => Q.y (T-s)) (-Q.w (T-t)) t := by
    simpa only [Function.comp_def,neg_smul,one_smul] using! (G.flow _ hq).dy.scomp t hm
  have ha := H.radial_deriv hp
  have hb := (G.radial_deriv hq).comp t hm
  have hg := (H.fan.jet hp).pair hx hy
  have he := G.speed hq
  unfold Path.energy2 at he
  convert! ((((hb.const_mul (-4)).add (hm.const_mul (6*Q.h D S))).sub (ha.const_mul 3)).add
    ((hasDerivAt_id' t).const_mul (6*P.h D T))).sub hg using 1
  simp only [Euler.matrix_zero,Euler.defect,returnLoss,Form.flow_eval,norm_sub_sq_real,norm_neg]
  linarith only [he]

lemma returning_mono : MonotoneOn (returning D P Q T S) (Icc S T) := by
  have hs : Icc S T ⊆ Ioc 0 T := fun _ h => ⟨G.time.trans_le h.1,h.2⟩
  have hmap : MapsTo (fun s => T-s) (Icc S T) (Icc 0 S) :=
    fun _ h => ⟨sub_nonneg.mpr h.2,by linarith only [hT,h.1]⟩
  have hc : ContinuousOn (fun s => T-s) (Icc S T) := continuousOn_const.sub continuousOn_id
  have hx := G.xc.comp hc hmap
  have hy := G.yc.comp hc hmap
  obtain ⟨ha,hb,hd⟩ := H.tensor_cont
  apply mono_closed _ (fun _ h => H.returning_deriv G hT h)
  · intro t ht
    have hp : t ∈ Ioo 0 T := ⟨G.time.trans ht.1,ht.2⟩
    have hq : T-t ∈ Ioo 0 S := ⟨sub_pos.mpr ht.2,by linarith only [hT,ht.1]⟩
    exact add_nonneg (D.defect_nonneg (H.regular hp) (G.regular hq))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hg : ContinuousOn (fun t => (P.tensor t).Q (Q.x (T-t)) (Q.y (T-t))) (Icc S T) :=
    (((ha.mono hs).mul (hx.norm.pow 2)).add ((continuousOn_const.mul (hb.mono hs)).mul
      (hx.inner hy))).add ((hd.mono hs).mul (hy.norm.pow 2))
  exact ((((continuousOn_const.mul (G.radial_cont.comp hc hmap)).add
    (continuousOn_const.mul hc)).sub (continuousOn_const.mul
      (H.radial_cont.mono (hs.trans Ioc_subset_Icc_self)))).add
        (continuousOn_const.mul continuousOn_id)).sub hg

/-- The comparison arc can have any endpoint. Use it for the first half
and traverse it in reverse for the second. The two boundary terms at
the fold cancel. At time T the comparison curve is back at the origin. -/
theorem folded :
    2*P.valueAt D T - P.radial T ≤ 4*Q.valueAt D S := by
  have hs : S ∈ Ioo 0 T := ⟨G.time,by linarith only [hT,G.time]⟩
  have h1 := (H.restrict hs).end_nonneg G
  have h2 := H.returning_mono G hT (left_mem_Icc.mpr hs.2.le)
    (right_mem_Icc.mpr hs.2.le) hs.2.le
  unfold balance comparison at h1
  rw [H.hr hs] at h1
  unfold returning at h2
  rw [sub_self,G.radial_zero,G.x0,G.y0,show T-S = S by linarith only [hT]] at h2
  have hz : (P.tensor T).Q (0:E) 0 = 0 := by simp [Form.Q]
  rw [hz] at h2
  unfold Path.valueAt
  linarith only [h1,h2]

end Flight

end ThreeBody
