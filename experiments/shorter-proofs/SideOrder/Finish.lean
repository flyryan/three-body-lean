module

public import SideOrder.Arrival

/-! # What the launch inequalities imply -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

def ordered (M : Masses) (X : Bodies Plane) :=
  ∃ T q v, q 0 = X ∧ FirstLine M T q v ∧ ∀ t ∈ Icc 0 T, SameOrder X (q t)

lemma compare {X Y : Bodies Plane} (x : sorted X) (y : sorted Y) : SameOrder X Y := by
  have step {Z : Bodies Plane} (z : sorted Z) :=
    (B_pos.mp z.2).trans (A_pos.mp z.1)
  exact ⟨mul_pos_of_neg_of_neg (neg_pos.mp x.1) (neg_pos.mp y.1),
    mul_pos_of_neg_of_neg (sub_neg.mpr (B_pos.mp x.2)) (sub_neg.mpr (B_pos.mp y.2)),
    mul_pos (sub_pos.mpr (step x)) (sub_pos.mpr (step y))⟩

theorem finish (H : Drop M s q v) (hσ : σ^2 = 1) (hm : heavy M)
    (hS : ∀ u ∈ Icc 0 s, 0 < S σ (q u)) (hc : strict σ (q s) (v s)) :
    Lands M (q 0) ∧ (sorted (q 0) → ordered M (q 0)) := by
  obtain ⟨T,z,L⟩ := reaches H hσ hm hS hc
  let p := fun t => (z t).1
  let w := fun t => (z t).2
  have h₀ : z 0 = (q 0,v 0) := L.agrees (left_mem_Icc.mpr H.time.le)
  have h₁ : z s = (q s,v s) := L.agrees (right_mem_Icc.mpr H.time.le)
  have hp : p 0 = q 0 := congrArg Prod.fst h₀
  have ha : Arc M σ T p w :=
    ⟨L.ordinary,fun u hu => (L.motion u hu).fst,fun u hu => (L.motion u hu).snd,L.positive⟩
  have he : FirstLine M T p w := by
    refine ⟨H.time.trans L.length,(congrArg Prod.snd h₀).trans H.rest,L.ordinary,
      ha.speed,ha.newton,fun u hu => oriented hσ (ha.positive u hu),?_⟩
    rw [← square hσ,show S σ (p T) = 0 from L.finish]
    norm_num
  constructor
  · have hd : strict σ (p s) (w s) := by unfold p w; rw [h₁];exact hc
    have hs := ha.keep hm H.time.le hd.1 (.inr hd.2.1) T (right_mem_Icc.mpr L.length.le)
    have h := A_pos.mp hs.1
    exact ⟨T,p,w,hp,he,middle_of_largest (he.ordinary T (right_mem_Icc.mpr he.time.le))
      he.finish h.le ((B_pos.mp hs.2).trans h).le⟩
  intro ho
  exact ⟨T,p,w,hp,he,fun t ht => compare ho
    (ha.keep hm le_rfl (hp.symm ▸ ho) (.inl he.rest) t ht)⟩

lemma commit (H : Drop M T q v) (hm : heavy M)
    (hS : ∀ u ∈ Icc 0 T, 0 < S σ (q u))
    (ho : ∀ t ∈ Ioc 0 T, sorted (q t)) : strict σ (q T) (v T) := by
  have L := arc H hS
  have h := fun t (ht : t ∈ Ioo 0 T) => ho t (Ioo_subset_Ioc_self ht)
  have grow := (L.time hm le_rfl H.time (hS T (right_mem_Icc.mpr H.time.le))
    (.inl H.rest) h).1
  have zero : closing σ (q 0) (v 0) = 0 := by simp [H.rest,closing,R,rightGap,det]
  exact ⟨ho T (right_mem_Ioc.mpr H.time),(L.gain hm le_rfl le_rfl H.time h (.inl H.rest)).1,
    zero ▸ grow⟩

lemma launch (M : Masses) (hQ : triangle Q) (hm : heavy M) (ho : sorted Q) :
    ordered M Q := by
  obtain ⟨σ,hσ,hs⟩ := orientation hQ
  let p := fun z : State Plane => 0 < S σ z.1
  have near : ∀ᶠ z in 𝓝 (Q,(0 : Bodies Plane)), p z :=
    (show Continuous (signed σ) by unfold signed S det leftGap rightGap;fun_prop).continuousAt.eventually
      (lt_mem_nhds hs)
  obtain ⟨T,hT,f,_,hf⟩ := continuous_release M hQ near
  obtain ⟨he,H,hS⟩ := hf.self_of_nhds
  have hi := (arc H hS).keep hm le_rfl (by rw [he];exact ho) (.inl H.rest)
  have hc := commit H hm hS fun t ht => hi t (Ioc_subset_Icc_self ht)
  rw [← he] at ho ⊢
  exact (finish H hσ hm hS hc).2 ho

end ThreeBody.Release.Planar
