module

public import ThreeBody.ReleasePlacement

/-! # A single rigid motion matches the complete ordinary histories -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable (R : E ≃ₗᵢ[ℝ] E) (a : E)

lemma place_accel (M : Masses) (Q : Bodies E) :
    M.accel (placeAt R a Q) = placeAt R 0 (M.accel Q) := by
  simp only [Masses.accel,placeAt,add_sub_add_right_eq_sub,add_zero,pull,← map_sub,
    R.norm_map,map_smul,map_add]
  simp only [map_sub,map_smul,map_neg]

lemma place_deriv {f : ℝ → E} {x : E} (h : HasDerivAt f x t) :
    HasDerivAt (fun u => R (f u)+a) (R x+0) t := by
  have h₁ := R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  simpa only [Function.comp_def,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,add_zero] using! h₁.add_const a

lemma place_motion (h : HasDerivAt q V t) :
    HasDerivAt (fun u => placeAt R a (q u)) (placeAt R 0 V) t :=
  (place_deriv R a h.fst).prodMk
    ((place_deriv R a h.snd.fst).prodMk (place_deriv R a h.snd.snd))

theorem Contact.place (H : Contact M T q v) :
    Contact M T (fun u => placeAt R a (q u)) (fun u => placeAt R 0 (v u)) := by
  refine ⟨H.time,by simp [H.rest,placeAt],?_,
    fun u hu => (place_rank R a _).mpr (H.rank u hu),
    fun u hu => place_motion R a (H.speed u hu),?_⟩
  · have := H.continuous
    unfold placeAt
    fun_prop
  intro u hu
  rw [place_accel]
  exact place_motion R 0 (H.newton u hu)

theorem FirstContact.place (H : FirstContact M T q v) :
    FirstContact M T (fun u => placeAt R a (q u)) (fun u => placeAt R 0 (v u)) := by
  refine ⟨H.toContact.place R a,?_⟩
  rw [line_iff,place_rank]
  exact (line_iff _).mp H.line

theorem Contact.congruent (H : Contact M T q v) (G : Contact M S p w)
    (ht : T ≤ S) (hs : SameDistances (q 0) (p 0)) :
    ∃ (U : E ≃ₗᵢ[ℝ] E) (b : E), (∀ t ∈ Icc 0 T, placeAt U b (q t) = p t) ∧
      ∀ t ∈ Ico 0 T, placeAt U 0 (v t) = w t := by
  obtain ⟨U,b,hb⟩ := hs.placement
  have K := H.place U b
  exact ⟨U,b,fun _ hu => K.positions_agree G hb ht hu,
    fun _ hu => congrArg Prod.snd (K.agree G hb hu (hu.2.trans_le ht))⟩

theorem FirstContact.determined (H : FirstContact M T q v) (G : FirstContact M S p w)
    (hs : SameDistances (q 0) (p 0)) : T = S ∧ SameDistances (q T) (p S) := by
  obtain ⟨U,b,hb⟩ := hs.placement
  obtain ⟨rfl,hq,_⟩ := (H.place U b).unique G hb
  have ht : placeAt U b (q T) = p T := hq (right_mem_Icc.mpr H.time.le)
  rw [← ht]
  exact ⟨rfl,(place_distances U b _).symm⟩

theorem Contact.rigid_inverse (H : Contact M T q v) (G : Contact M S p w)
    (hm : SameDistances (q T) (p S))
    (he : M.energyOf (q 0) (v 0) = M.energyOf (p 0) (w 0)) :
    T = S ∧ ∃ (U : E ≃ₗᵢ[ℝ] E) (b : E), (∀ t ∈ Icc 0 T, placeAt U b (q t) = p t) ∧
      ∀ t ∈ Ico 0 T, placeAt U 0 (v t) = w t := by
  obtain ⟨ht,hs,_⟩ := H.recover G hm he
  exact ⟨ht,H.congruent G ht.le hs⟩

end ThreeBody.Release
