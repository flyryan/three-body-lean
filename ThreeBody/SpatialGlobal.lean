module

public import ThreeBody.SpatialContinue

/-! # The rescaled spatial field generates a unique whole-line motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

def Full (M : Masses) (e : ℝ) (z : ℝ → Phase) : Prop :=
  ∀ t, 0 < R (z t) ∧ HasDerivAt z (flow M e (z t)) t

lemma Full.cont (h : Full M e z) : Continuous z :=
  continuous_iff_continuousAt.mpr fun t => (h t).2.continuousAt

lemma Full.reverse (h : Full M e z) (t : ℝ) :
    HasDerivAt (fun s => z (-s)) (along M e (-1) (z (-t))) t := by
  exact (h (-t)).2.scomp t (hasDerivAt_id' t).neg

lemma Full.unique (hz : Full M e z) (hw : Full M e w) (he : z 0 = w 0) : z = w := by
  funext t
  rcases le_total 0 t with ht|ht
  · have a : FlowPiece (flow M e) (· ∈ region) t z := fun u _ => hz u
    have b : FlowPiece (flow M e) (· ∈ region) t w := fun u _ => hw u
    exact a.same b (fun _ h => flow_smooth M e h) he (right_mem_Icc.mpr ht)
  have a : FlowPiece (along M e (-1)) (· ∈ region) (-t) (fun u => z (-u)) :=
    fun u _ => ⟨(hz (-u)).1,hz.reverse u⟩
  have b : FlowPiece (along M e (-1)) (· ∈ region) (-t) (fun u => w (-u)) :=
    fun u _ => ⟨(hw (-u)).1,hw.reverse u⟩
  simpa only [neg_neg] using a.same b (fun _ h => along_smooth M e _ h)
    (by simpa only [neg_zero] using he) (right_mem_Icc.mpr (neg_nonneg.mpr ht))

theorem complete_flow (M : Masses) (e : ℝ) (hp : 0 < R p) :
    ∃! z : ℝ → Phase, z 0 = p ∧ Full M e z := by
  obtain ⟨z,hz,h⟩ := forward M e hp (k := 1) (by simp)
  obtain ⟨w,hw,h'⟩ := forward M e hp (k := -1) (by simp)
  let y (t : ℝ) := if t ≤ 0 then w (-t) else z t
  have hl (t : ℝ) (ht : t ≤ 0) : y t = w (-t) := ite_eq_left ht
  have hr (t : ℝ) (ht : 0 ≤ t) : y t = z t := by
    rcases ht.eq_or_lt with hn|hn
    · rw [← hn,hl 0 le_rfl,neg_zero,hw,hz]
    exact ite_eq_right hn.not_ge
  have dl (t : ℝ) (ht : t ≤ 0) :
      HasDerivAt (fun s => w (-s)) (flow M e (y t)) t := by
    rw [hl t ht]
    have hd := (h' (-t) (neg_nonneg.mpr ht)).2.scomp t (hasDerivAt_id' t).neg
    simpa only [along,Function.comp_def,Pi.neg_apply,neg_one_smul,neg_neg] using hd
  have dr (t : ℝ) (ht : 0 ≤ t) : HasDerivAt z (flow M e (y t)) t := by
    rw [hr t ht]
    simpa only [along,one_smul] using (h t ht).2
  have h₀ := (hr 0 le_rfl).trans hz
  have hc : Full M e y := by
    intro t
    constructor
    · rcases le_total t 0 with ht|ht
      · rw [hl t ht]; exact (h' _ (neg_nonneg.mpr ht)).1
      rw [hr t ht]; exact (h _ ht).1
    rcases lt_trichotomy t 0 with ht|rfl|ht
    · exact (dl t ht.le).congr_of_eventuallyEq
        (eventually_of_mem (ge_mem_nhds ht) fun u hu => hl u hu)
    · have h₁ : HasDerivWithinAt y (flow M e (y 0)) (Iic 0) 0 :=
        (dl 0 le_rfl).hasDerivWithinAt.congr_of_mem (fun u hu => hl u hu) self_mem_Iic
      have h₂ : HasDerivWithinAt y (flow M e (y 0)) (Ici 0) 0 :=
        (dr 0 le_rfl).hasDerivWithinAt.congr_of_mem (fun u hu => hr u hu) self_mem_Ici
      exact (h₁.union h₂).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
    exact (dr t ht.le).congr_of_eventuallyEq
      (eventually_of_mem (le_mem_nhds ht) fun u hu => hr u hu)
  exact ⟨y,⟨h₀,hc⟩,fun _ hh => hh.2.unique hc (hh.1.trans h₀.symm)⟩

end ThreeBody.Space
