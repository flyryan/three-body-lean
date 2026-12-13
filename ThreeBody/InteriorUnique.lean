module

public import ThreeBody.InteriorVelocity

/-! # Recovering the absolute velocities and the whole past in fixed coordinates -/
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

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

lemma reverse_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X}
    {u : X} (he : HasDerivAt f u (T-t)) :
    HasDerivAt (fun s => f (T-s)) (-u) t := by
  simpa only [Function.comp_def,neg_smul,one_smul] using
    he.scomp t ((hasDerivAt_id' t).const_sub T)

theorem past (H : Drop M T q v) (G : Drop M T p w) (he : q T = p T) (hv : v T = w T) :
    EqOn q p (Icc 0 T) ∧ EqOn v w (Icc 0 T) := by
  have hi {s : ℝ} (hs : s ∈ Icc 0 T) : T-s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hh := unique_regular (F := fun z => - field M z) (a := 0) (b := T)
    (f := fun s => phase q v (T-s)) (g := fun s => phase p w (T-s))
    (fun _ hs => reverse_deriv (H.own.motion _ (hi hs)))
    (fun _ hs => reverse_deriv (G.own.motion _ (hi hs)))
    (fun _ hs => (field_smooth M (H.rank _ (hi hs))).neg)
    (fun _ hs => (field_smooth M (G.rank _ (hi hs))).neg)
    (by simp only [phase,sub_zero,he,hv])
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : phase q v s = phase p w s := by
    have hb : phase q v (T-(T-s)) = phase p w (T-(T-s)) := hh (hi hs)
    rwa [sub_sub_cancel] at hb
  exact ⟨fun _ hs => congrArg Prod.fst (hz _ hs),fun _ hs => congrArg Prod.snd (hz _ hs)⟩

theorem final_velocity (H : Drop M T q v) (G : Drop M T p w) (he : q T = p T)
    (hb : M.binding (q 0) = M.binding (p 0)) : v T = w T := by
  have ht := right_mem_Icc.mpr H.time.le
  have hm : SameDistances (q T) (p T) := distances_eq.mp (congrArg distances he)
  have hg := (H.contact.inverse G.contact hm hb).2 _ (left_mem_Icc.mpr H.time.le)
  obtain ⟨R,a,hq,hv⟩ := H.contact.congruent G.contact le_rfl hg
  have ha := fixed_at H ht ((hq T ht).trans he.symm)
  have hc : ContinuousOn (fun s => placeAt R 0 (v s)) (Icc 0 T) :=
    fun _ hs => (place_motion R 0 (H.newton _ hs)).continuousAt.continuousWithinAt
  have hd : ContinuousOn w (Icc 0 T) :=
    fun _ hs => (G.newton _ hs).continuousAt.continuousWithinAt
  have h₁ : EqOn (fun s => placeAt R 0 (v s)) w (Ico 0 T) := fun _ hs => hv _ hs
  exact ha.symm.trans (h₁.of_subset_closure hc hd Ico_subset_Icc_self
    (by rw [closure_Ico H.time.ne]) ht)

theorem determined (H : Drop M T q v) (G : Drop M S p w) (he : q T = p S)
    (hb : M.binding (q 0) = M.binding (p 0)) :
    T = S ∧ EqOn q p (Icc 0 T) ∧ EqOn v w (Icc 0 T) := by
  have ht := (H.contact.clock G.contact (distances_eq.mp (congrArg distances he))).mpr hb
  subst S
  exact ⟨rfl,past H G he (final_velocity H G he hb)⟩

/-- A snapshot before the first alignment fixes even the velocity at the snapshot.
The functions need only agree during the physical interval. -/
theorem snapshot [ProperSpace E] (M : Masses) (hh : 0 < h) (ht : triangle Q)
    (hu : h < M.binding Q) :
    ∃ T : ℝ, ∃ q v : ℝ → Bodies E, Drop M T q v ∧ M.binding (q 0) = h ∧ q T = Q ∧
      ∀ S : ℝ, ∀ p w : ℝ → Bodies E, Drop M S p w → M.binding (p 0) = h → p S = Q →
        T = S ∧ EqOn q p (Icc 0 T) ∧ EqOn v w (Icc 0 T) := by
  obtain ⟨T,q,v,H,hq,hT⟩ := interior M hh ht hu
  exact ⟨T,q,v,H,hq,hT,fun _ _ _ G he hs => determined H G (hT.trans hs.symm) (hq.trans he.symm)⟩

end Slice

end ThreeBody.Release
