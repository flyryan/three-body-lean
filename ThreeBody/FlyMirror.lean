module

public import ThreeBody.FlyAvoid

/-! # Time reversal combined with interchange of the two close masses -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

def mirror (p : Phase) : Phase := (root p,-rate p,-outer p,speed p,innerEnergy p)

lemma mirror_mirror (p : Phase) : mirror (mirror p) = p := by
  simp [mirror,root,rate,outer,speed,innerEnergy]

lemma mirror_cont : Continuous mirror := by
  unfold mirror root rate outer speed innerEnergy
  fun_prop

lemma mirror_sides (p : Phase) :
    minus (mirror p) = -plus p ∧ plus (mirror p) = -minus p := by
  constructor <;> simp only [minus,plus,base,mirror,root,outer] <;> abel

lemma mirror_valid {p : Phase} (hp : p ∈ domain) : mirror p ∈ domain := by
  change 0 < ‖minus (mirror p)‖ ∧ 0 < ‖plus (mirror p)‖
  rw [(mirror_sides p).1,(mirror_sides p).2,norm_neg,norm_neg]
  exact ⟨hp.2,hp.1⟩

lemma mirror_forces (p : Phase) :
    tide (mirror p) = tide p ∧ gravity (mirror p) = -gravity p := by
  have neg (x : ℂ) : pull (-x) = -pull x := by rw [pull,pull,norm_neg,smul_neg]
  rw [tide,gravity,(mirror_sides p).1,(mirror_sides p).2,neg,neg,tide,gravity]
  constructor <;> module

lemma mirror_field (p : Phase) : field (mirror p) = -mirror (field p) := by
  simp only [field,bend,change,(mirror_forces p).1,(mirror_forces p).2]
  simp [mirror,rate,root,innerEnergy,speed,length,outer,flowBase]
  ring

lemma mirror_deriv {z : ℝ → Phase} {p : Phase} (h : HasDerivAt z p t) :
    HasDerivAt (mirror ∘ z) (mirror p) t := by
  have hu : HasDerivAt (root ∘ z) (root p) t := h.fst
  have hw : HasDerivAt (rate ∘ z) (rate p) t := h.snd.fst
  have hy : HasDerivAt (outer ∘ z) (outer p) t := h.snd.snd.fst
  have hv : HasDerivAt (speed ∘ z) (speed p) t := h.snd.snd.snd.fst
  have hh : HasDerivAt (innerEnergy ∘ z) (innerEnergy p) t := h.snd.snd.snd.snd
  exact hu.prodMk (hw.neg.prodMk (hy.neg.prodMk (hv.prodMk hh)))

def Future (z : ℝ → Phase) := ∀ t ≥ 0, z t ∈ domain ∧ HasDerivAt z (field (z t)) t

lemma Future.part {z : ℝ → Phase} (H : Future z) (T : ℝ) : Run z T :=
  fun _ ht => H _ ht.1

lemma turn_back {z : ℝ → Phase} (H : Future z) (ht : t ≤ 0) :
    HasDerivAt (fun s => mirror (z (-s))) (field (mirror (z (-t)))) t := by
  have hh := (mirror_deriv (H _ (neg_nonneg.mpr ht)).2).scomp t (hasDerivAt_id' t).neg
  rw [mirror_field]
  simpa only [Function.comp_def,Pi.neg_apply,neg_one_smul] using hh

def joined (z w : ℝ → Phase) (s : ℝ) := if s ≤ 0 then mirror (w (-s)) else z s

variable {z w : ℝ → Phase}

lemma joined_left (z w : ℝ → Phase) (ht : t ≤ 0) :
    joined z w t = mirror (w (-t)) := ite_eq_left ht

lemma joined_right (h : w 0 = mirror (z 0)) (ht : 0 ≤ t) : joined z w t = z t := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,joined_left _ _ le_rfl,neg_zero,h,mirror_mirror]
  exact ite_eq_right he.not_ge

theorem join_complete (Z : Future z) (W : Future w) (h : w 0 = mirror (z 0)) :
    Complete (joined z w) := by
  intro t
  constructor
  · rcases le_total t 0 with ht|ht
    · rw [joined_left z w ht]
      exact mirror_valid (W _ (neg_nonneg.mpr ht)).1
    rw [joined_right h ht]
    exact (Z _ ht).1
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [joined_left z w ht.le]
    exact (turn_back W ht.le).congr_of_eventuallyEq
      (eventually_of_mem (ge_mem_nhds ht) fun _ hu => joined_left z w hu)
  · have hl : HasDerivWithinAt (joined z w) (field (joined z w 0)) (Iic 0) 0 := by
      rw [joined_left z w le_rfl]
      exact (turn_back W le_rfl).hasDerivWithinAt.congr_of_mem
        (fun _ hu => joined_left z w hu) self_mem_Iic
    have hr : HasDerivWithinAt (joined z w) (field (joined z w 0)) (Ici 0) 0 := by
      rw [joined_right h le_rfl]
      exact (Z _ le_rfl).2.hasDerivWithinAt.congr_of_mem
        (fun _ hu => joined_right h hu) self_mem_Ici
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  rw [joined_right h ht.le]
  exact (Z _ ht.le).2.congr_of_eventuallyEq
    (eventually_of_mem (le_mem_nhds ht) fun _ hu => joined_right h hu)

end ThreeBody.Release.Escape.Lift
