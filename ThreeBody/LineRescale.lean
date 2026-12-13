module

public import ThreeBody.GaugeContinuity
public import ThreeBody.TimeEnergy

/-! # Changing the energy on both the open and the closed lineup map -/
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

variable [ProperSpace E] {A : Axes E}

open Slice Hill
variable {C : Axes E}

lemma actual_motion (A : Axes E) (X : Domain E M h) :
    ∃ q v : ℝ → Bodies E, FirstContact M (entry A X).2.1 q v ∧
      M.binding (q 0) = h ∧ distances (q 0) = X.val ∧
      distances (q (entry A X).2.1) = firstMap X := by
  obtain ⟨hq,hb,hd⟩ := Slice.rank X A
  obtain ⟨q,v,he,H⟩ := first_contact M hq
  rw [← he] at hb hd
  have hw := (firstMap_iff X _).mpr ⟨_,_,_,H,hb,hd,rfl⟩
  exact ⟨q,v,H,hb,hd,hw.symm⟩

lemma motion_entry (A : Axes E) (H : FirstContact M T q v) (hb : M.binding (q 0) = h) :
    (distances (q 0),T,distances (q T)) ∈ range (entry A (M := M) (h := h)) := by
  let X : Domain E M h := ⟨distances (q 0),q 0,H.rank 0 (left_mem_Ico.mpr H.time),hb,rfl⟩
  obtain ⟨p,w,G,_,hd,he⟩ := actual_motion A X
  have ht := (G.determined H (distances_eq.mp hd)).1
  have hr := (firstMap_iff X _).mpr ⟨_,_,_,H,hb,rfl,rfl⟩
  exact ⟨X,Prod.ext rfl (Prod.ext ht hr)⟩

lemma resize_entry (C : Axes E) (hk : 0 < k) (X : Domain E M h) :
    (k⁻¹ • X.val,(entry A X).2.1 / factor k,k⁻¹ • firstMap X)
      ∈ range (entry C (M := M) (h := k*h)) := by
  obtain ⟨q,v,H,hb,hd,he⟩ := actual_motion A X
  have ht := div_pos H.time (factor_pos hk)
  have hw := mul_div_cancel₀ (entry A X).2.1 (factor_pos hk).ne'
  have G := scaled_first hk ht (q := q) (v := v) (M := M) (by rw [hw];exact H)
  have hn : M.binding (unscale k q 0) = k*h := by
    rw [unscale,mul_zero,scale_binding M _ hk,hb]
  have hh := motion_entry C G hn
  rwa [unscale,unscale,hw,mul_zero,lengths_scale _ (inv_pos.mpr hk),
    lengths_scale _ (inv_pos.mpr hk),hd,he] at hh

lemma resize_graph (C : Axes E) (hk : 0 < k) (x : graph A M h) :
    (k⁻¹ • source x,duration x / factor k,k⁻¹ • finish x) ∈ graph C M (k*h) := by
  let f (x : Entry) : Entry := (k⁻¹ • x.1,x.2.1 / factor k,k⁻¹ • x.2.2)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨g,hg⟩ := sequence_of x.property
  apply isClosed_closure.mem_of_tendsto ((hc.tendsto x.val).comp hg)
  exact Eventually.of_forall fun i => subset_closure (resize_entry (A := A) C hk (g i))

theorem scaled_record (A : Axes E) (hk : 0 < k) (hs : s ∈ possible E M h) :
    k⁻¹ • s ∈ possible E M (k*h) := by
  obtain ⟨X,rfl⟩ := hs
  obtain ⟨Y,he⟩ := resize_entry (A := A) A hk X
  exact ⟨Y,congrArg (fun e => e.2.2) he⟩

theorem scaled_closure (A : Axes E) (hh : 0 < h) (hk : 0 < k)
    (hs : s ∈ closure (possible E M h)) : k⁻¹ • s ∈ closure (possible E M (k*h)) := by
  rw [← finishes A M hh] at hs
  obtain ⟨x,rfl⟩ := hs
  rw [← finishes A M (mul_pos hk hh)]
  exact ⟨⟨_,resize_graph A hk x⟩,rfl⟩

theorem normalize_record (A : Axes E) (M : Masses) (hh : 0 < h) (s : Triple) :
    (s ∈ possible E M h ↔ h • s ∈ possible E M 1) ∧
    (s ∈ closure (possible E M h) ↔ h • s ∈ closure (possible E M 1)) := by
  refine ⟨⟨fun hg => ?_,fun hg => ?_⟩,⟨fun hg => ?_,fun hg => ?_⟩⟩
  · simpa only [inv_inv,inv_mul_cancel₀ hh.ne'] using scaled_record A (inv_pos.mpr hh) hg
  · simpa only [inv_smul_smul₀ hh.ne',mul_one] using scaled_record A hh hg
  · simpa only [inv_inv,inv_mul_cancel₀ hh.ne'] using scaled_closure A hh (inv_pos.mpr hh) hg
  simpa only [inv_smul_smul₀ hh.ne',mul_one] using scaled_closure A one_pos hh hg

end Edge

end ThreeBody.Release
