module

public import ThreeBody.FlyRetain

/-! # A controlled finite segment can be varied from either endpoint -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

def segment (d : ℝ) (p : Phase) := p ∈ domain ∧ near d p

def Route (d T : ℝ) (p q : Phase) := 0 ≤ T ∧
  ∃ z, z 0 = p ∧ z T = q ∧ FlowPiece field (segment d) T z

def reaches (d : ℝ) (P : Phase → Prop) (p : Phase) :=
  ∃ T > 0, ∃ q, Route d T p q ∧ P q

lemma Run.route (H : Run z T) (ht : 0 ≤ T) (hn : ∀ t ∈ Icc 0 T, near d (z t)) :
    Route d T (z 0) (z T) :=
  ⟨ht,z,rfl,rfl,fun t h => ⟨⟨H.valid h,hn t h⟩,H.deriv h⟩⟩

lemma segment_open (h : segment d p) : ∀ᶠ q in 𝓝 p, segment d q :=
  (eventually_mem_set.mpr (domain_open.mem_nhds h.1)).and (near_open d h.2)

lemma segment_mirror (h : segment d p) : segment d (mirror p) :=
  ⟨mirror_valid h.1,close_neg.mpr h.2⟩

lemma Constraints.mirror (h : Constraints p) : Constraints (Lift.mirror p) := by
  refine ⟨(mirror_defect _).trans h.defect_one,?_⟩
  have he := h.spin_zero
  simp only [spin,area,Lift.mirror,root,rate,outer,speed,Complex.neg_re,Complex.neg_im] at he ⊢
  linarith only [he]

lemma Run.constraints (H : Run z T) (ht : t ∈ Icc 0 T) :
    Constraints (z t) ↔ Constraints (z 0) := by
  exact ⟨fun h => ⟨(H.defect_eq ht).symm.trans h.defect_one,
      (H.spin_eq ht).symm.trans h.spin_zero⟩,
    fun h => ⟨(H.defect_eq ht).trans h.defect_one,(H.spin_eq ht).trans h.spin_zero⟩⟩

namespace Route
variable (H : Route d T p q)
include H

lemma path : ∃ z, z 0 = p ∧ z T = q ∧ Run z T ∧ ∀ t ∈ Icc 0 T, near d (z t) := by
  obtain ⟨_,z,hz,he,h⟩ := H
  exact ⟨z,hz,he,fun t ht => ⟨(h t ht).1.1,(h t ht).2⟩,fun t ht => (h t ht).1.2⟩

lemma constraints : Constraints p ↔ Constraints q := by
  obtain ⟨z,rfl,rfl,h,_⟩ := H.path
  exact (h.constraints (right_mem_Icc.mpr H.1)).symm

lemma trans {b : Phase} (G : Route d S q b) : Route d (T+S) p b := by
  obtain ⟨hT,x,rfl,rfl,hx⟩ := H
  obtain ⟨hS,y,hy,rfl,h⟩ := G
  have ht := le_add_of_nonneg_right (a := T) hS
  refine ⟨add_nonneg hT hS,splice x y T,before _ _ hT,?_,hx.link ?_ hy⟩
  · rw [after hy ht,add_sub_cancel_left]
  rwa [add_sub_cancel_left]

lemma reverse : Route d T (mirror q) (mirror p) := by
  obtain ⟨hT,x,rfl,rfl,hx⟩ := H
  refine ⟨hT,fun t => mirror (x (T-t)),by simp,by simp,?_⟩
  intro t ht
  have hi := hx (T-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨segment_mirror hi.1,?_⟩
  have hh := (mirror_deriv hi.2).scomp t ((hasDerivAt_id' t).const_sub T)
  rw [mirror_field]
  simpa only [Function.comp_def,neg_one_smul] using hh

lemma forward {P : Phase → Prop} (hp : ∀ᶠ b in 𝓝 q, P b) :
    ∀ᶠ a in 𝓝 p, ∃ b, Route d T a b ∧ P b := by
  obtain ⟨ht,x,rfl,rfl,hx⟩ := H
  filter_upwards [hx.tracked ht (fun _ h => field_regular _ h.1)
    (fun _ h => segment_open h) P hp] with a ha
  obtain ⟨w,hw,h,he⟩ := ha
  exact ⟨_,⟨ht,w,hw,rfl,h⟩,he⟩

lemma backward {P : Phase → Prop} (hp : ∀ᶠ a in 𝓝 p, P a) :
    ∀ᶠ b in 𝓝 q, ∃ a, Route d T a b ∧ P a := by
  have hm : ∀ᶠ a in 𝓝 (mirror p), P (mirror a) :=
    mirror_cont.continuousAt.eventually (by rw [mirror_mirror];exact hp)
  filter_upwards [mirror_cont.continuousAt.eventually (H.reverse.forward hm)] with b hb
  obtain ⟨a,ha,h⟩ := hb
  have hh := ha.reverse
  rw [mirror_mirror] at hh
  exact ⟨_,hh,h⟩

end Route

end ThreeBody.Release.Escape.Lift
