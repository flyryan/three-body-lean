module

public import ThreeBody.Variation

/-! # A fixed-duration smoothed variational problem for a general inverse-distance potential -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open MeasureTheory
namespace Variational.Fixed
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {p q : E} {δ K L B : ℝ} {x y : ℝ → E}

def potential (D : Euler ι) (δ : ℝ) (x y : ℝ → E) :=
  ∫ t in (0:ℝ)..1, D.soft δ (x t) (y t)

structure Best (D : Euler ι) (p q : E) (δ K L : ℝ) (x y : ℝ → E) : Prop where
  px : Kinetic p x K
  py : Kinetic q y L
  xc : Continuous x
  yc : Continuous y
  least : ∀ K' L' u v, Kinetic p u K' → Kinetic q v L' →
    K+L+potential D δ x y ≤ K'+L'+potential D δ u v

lemma nonneg (D : Euler ι) (hδ : 0 < δ) (x y : ℝ → E) : 0 ≤ potential D δ x y := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t _
  exact Finset.sum_nonneg (fun i _ =>
    (div_pos (D.pos i) (Real.sqrt_pos.mpr (D.positive_dist hδ (x t) (y t) i))).le)

abbrev Pair (E : Type*) [NormedAddCommGroup E] := (C(ℝ,E) × C(ℝ,E)) × ℝ × ℝ

def domain (p q : E) (B : ℝ) : Set (Pair E) :=
  ((family E (2*B) ×ˢ family E (2*B)) ×ˢ (Icc 0 B ×ˢ Icc 0 B)) ∩
  {z | Kinetic p z.1.1 z.2.1 ∧ Kinetic q z.1.2 z.2.2}

def score (D : Euler ι) (δ : ℝ) (z : Pair E) := z.2.1+z.2.2+potential D δ z.1.1 z.1.2

lemma compact [ProperSpace E] (p q : E) (hB : 0 < B) :
    IsCompact (domain p q B) := by
  have hC : IsCompact (family E (2*B)) := family_compact (by positivity)
  have hP : Continuous (fun z : Pair E => z.1.1) := continuous_fst.fst
  have hQ : Continuous (fun z : Pair E => z.1.2) := continuous_fst.snd
  exact ((hC.prod hC).prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (closed_both (kinetic_closed hP continuous_snd.fst p)
      (kinetic_closed hQ continuous_snd.snd q))

lemma potential_cont (D : Euler ι) {X : Type*} [TopologicalSpace X] {f g : X → C(ℝ,E)}
    (hδ : 0 < δ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => potential D δ (f z) (g z)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t => D.soft δ (f z t) (g z t))
  unfold Function.uncurry
  exact D.soft_comp hδ ((hf.comp continuous_fst).eval continuous_snd)
    ((hg.comp continuous_fst).eval continuous_snd)

lemma score_cont (D : Euler ι) (hδ : 0 < δ) : Continuous (score (E := E) D δ) := by
  have hf : Continuous (fun z : Pair E => z.1.1) := continuous_fst.fst
  have hg : Continuous (fun z : Pair E => z.1.2) := continuous_fst.snd
  have hp := potential_cont D hδ hf hg
  exact (continuous_snd.fst.add continuous_snd.snd).add hp

lemma enter (hδ : 0 < δ) (H : Kinetic p x K) (G : Kinetic q y L)
    (hb : K+L+potential D δ x y ≤ B) :
    ∃ z ∈ domain p q B, score D δ z = K+L+potential D δ x y := by
  have hp := nonneg D hδ x y
  have hk : K ≤ B := by linarith only [hb,hp,G.nonneg]
  have hl : L ≤ B := by linarith only [hb,hp,H.nonneg]
  let z : Pair E := ((stop x H.cont,stop y G.cont),K,L)
  have hz : z ∈ domain p q B :=
    ⟨⟨⟨H.control (mul_le_mul_of_nonneg_left hk (by norm_num)),
         G.control (mul_le_mul_of_nonneg_left hl (by norm_num))⟩,
       ⟨⟨H.nonneg,hk⟩,⟨G.nonneg,hl⟩⟩⟩,
      H.congr (stop_eq H.cont),G.congr (stop_eq G.cont)⟩
  refine ⟨z,hz,?_⟩
  have hh : potential D δ z.1.1 z.1.2 = potential D δ x y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp only [z,stop_eq H.cont ht,stop_eq G.cont ht]
  rw [score,hh]

theorem exists_best [ProperSpace E] (D : Euler ι) (p q : E) (hδ : 0 < δ) (hs : 0 < ‖p‖^2+‖q‖^2) :
    ∃ K L x y, Best D p q δ K L x y := by
  let B := ‖p‖^2/2+‖q‖^2/2+potential D δ (fun t => t • p) (fun t => t • q)
  have hB : 0 < B := by
    unfold B
    linarith only [hs,nonneg D hδ (fun t : ℝ => t • p) (fun t : ℝ => t • q)]
  obtain ⟨w,hw,he⟩ := enter hδ (straight p) (straight q) (le_refl B)
  obtain ⟨z,hz,hmin⟩ := (compact p q hB).exists_isMinOn ⟨w,hw⟩
    (score_cont D hδ).continuousOn
  refine ⟨z.2.1,z.2.2,z.1.1,z.1.2,hz.2.1,hz.2.2,z.1.1.continuous,z.1.2.continuous,?_⟩
  intro K L x y H G
  change score D δ z ≤ _
  rcases le_total (K+L+potential D δ x y) B with hb|hb
  · obtain ⟨u,hu,hu'⟩ := enter hδ H G hb
    exact (hmin hu).trans_eq hu'
  exact ((hmin hw).trans_eq he).trans hb

end Variational.Fixed

end ThreeBody
