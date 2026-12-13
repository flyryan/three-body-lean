module

public import ThreeBody.SpatialBall
public import ThreeBody.SpaceStability

/-! # A bounded trajectory from every approximate center inside the ball -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Steps

variable {v w : ℝ → Sphere} {A B : Sphere} {N j : ℕ} {b d ε δ : ℝ}

structure Bounded (M : Masses) (e : ℝ) (v : ℝ → Sphere) : Prop where
  deriv : ∀ t, HasDerivAt v (sphereField M e (v t)) t
  bound : ∀ t, ‖v t‖ ≤ 1

lemma bounded_globe (H : Run M e z) : Bounded M e (globe M e z) :=
  ⟨H.globe_deriv,globe_bound _ _ _⟩

theorem ball_flow (M : Masses) (e : ℝ) (hx : sq A ≤ 1) :
    ∃ v : ℝ → Sphere, v 0 = A ∧ Bounded M e v := by
  obtain ⟨f,hf,F⟩ := forward_ball M e 1 hx
  obtain ⟨g,hg,G⟩ := forward_ball M e (-1) hx
  let y (t : ℝ) := if t ≤ 0 then g (-t) else f t
  have hl (t : ℝ) (ht : t ≤ 0) : y t = g (-t) := ite_eq_left ht
  have hr (t : ℝ) (ht : 0 ≤ t) : y t = f t := by
    rcases ht.eq_or_lt with hn|hn
    · rw [←hn,hl 0 le_rfl,neg_zero,hg,hf]
    exact ite_eq_right hn.not_ge
  have dl (t : ℝ) (ht : t ≤ 0) :
      HasDerivAt (fun s => g (-s)) (sphereField M e (y t)) t := by
    rw [hl t ht]
    have hd := (G (-t) (neg_nonneg.mpr ht)).2.scomp t (hasDerivAt_id' t).neg
    simpa only [signedField,Function.comp_def,Pi.neg_apply,neg_one_smul,neg_neg] using hd
  have dr (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (sphereField M e (y t)) t := by
    rw [hr t ht]
    simpa only [signedField,one_smul] using (F t ht).2
  refine ⟨y,(hr 0 le_rfl).trans hf,?_,?_⟩
  · intro t
    rcases lt_trichotomy t 0 with ht|rfl|ht
    · exact (dl t ht.le).congr_of_eventuallyEq
        (eventually_of_mem (ge_mem_nhds ht) fun u hu => hl u hu)
    · have h₁ : HasDerivWithinAt y (sphereField M e (y 0)) (Iic 0) 0 :=
        (dl 0 le_rfl).hasDerivWithinAt.congr_of_mem (fun u hu => hl u hu) self_mem_Iic
      have h₂ : HasDerivWithinAt y (sphereField M e (y 0)) (Ici 0) 0 :=
        (dr 0 le_rfl).hasDerivWithinAt.congr_of_mem (fun u hu => hr u hu) self_mem_Ici
      exact (h₁.union h₂).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
    exact (dr t ht.le).congr_of_eventuallyEq
      (eventually_of_mem (le_mem_nhds ht) fun u hu => hr u hu)
  intro t
  apply block_bound
  rcases le_total t 0 with ht|ht
  · rw [hl t ht]
    exact (G _ (neg_nonneg.mpr ht)).1
  rw [hr t ht]
  exact (F _ ht).1

lemma Bounded.shift (hv : Bounded M e v) (t : ℝ) :
    Bounded M e (fun s => v (t+s)) :=
  ⟨fun s => (hv.deriv (t+s)).comp_const_add t,fun _ => hv.bound _⟩

lemma Bounded.short (hv : Bounded M e v) (hw : Bounded M e w) (hs : |s| ≤ width M e) :
    ‖v s - w s‖ ≤ (20480/19994:ℝ) * ‖v 0 - w 0‖ :=
  step_lip_tight hv.deriv hv.bound hw.deriv hw.bound hs

end Steps

end ThreeBody.Space
