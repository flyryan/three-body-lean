module

public import ThreeBody.SoftCost

/-! # Attainment in the softened free-duration problem -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p q : E} {δ T K L B : ℝ} {x y : ℝ → E}

abbrev Candidate (E : Type*) [NormedAddCommGroup E] :=
  (C(ℝ,E) × C(ℝ,E)) × (ℝ × ℝ) × ℝ

def allowed (p q : E) (δ B : ℝ) : Set (Candidate E) :=
  let R := B*timeMax δ B
  ((family E (2*R) ×ˢ family E (2*R)) ×ˢ
      ((Icc 0 R ×ˢ Icc 0 R) ×ˢ Icc (timeMin p q B) (timeMax δ B))) ∩
  {z | Kinetic p z.1.1 z.2.1.1 ∧ Kinetic q z.1.2 z.2.1.2}

def score (δ : ℝ) (z : Candidate E) :=
  cost δ z.2.2 z.2.1.1 z.2.1.2 z.1.1 z.1.2

lemma allowed_compact [ProperSpace E] (p q : E) (hδ : 0 < δ) (hB : 0 < B) :
    IsCompact (allowed p q δ B) := by
  have hC : IsCompact (family E (2*(B*timeMax δ B))) :=
    family_compact (by unfold timeMax; positivity)
  have hP : Continuous (fun z : Candidate E => z.1.1) := continuous_fst.fst
  have hQ : Continuous (fun z : Candidate E => z.1.2) := continuous_fst.snd
  exact ((hC.prod hC).prod ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)).inter_right
    (closed_both (kinetic_closed hP continuous_snd.fst.fst p)
      (kinetic_closed hQ continuous_snd.fst.snd q))

lemma allowed_time (h : 0 < ‖p‖^2+‖q‖^2) (hB : 0 < B) {z : Candidate E}
    (hz : z ∈ allowed p q δ B) : 0 < z.2.2 :=
  lt_of_lt_of_le (div_pos h (mul_pos (by norm_num) hB)) hz.1.2.2.1

lemma score_cont (h : 0 < ‖p‖^2+‖q‖^2) (hδ : 0 < δ) (hB : 0 < B) :
    ContinuousOn (score (E := E) δ) (allowed p q δ B) := by
  have hp : Continuous (fun z : Candidate E => potential δ z.1.1 z.1.2) :=
    potential_cont hδ continuous_fst.fst continuous_fst.snd
  have ht : Continuous (fun z : Candidate E => z.2.2) := continuous_snd.snd
  have hk : Continuous (fun z : Candidate E => z.2.1.1+z.2.1.2) :=
    continuous_snd.fst.fst.add continuous_snd.fst.snd
  exact (hk.continuousOn.div ht.continuousOn (fun _ hz =>
    (allowed_time h hB hz).ne')).add (ht.mul hp).continuousOn

lemma enter (hδ : 0 < δ) (ht : 0 < T) (H : Kinetic p x K) (G : Kinetic q y L)
    (hb : cost δ T K L x y ≤ B) :
    ∃ z ∈ allowed p q δ B, score δ z = cost δ T K L x y := by
  obtain ⟨ha,hb',hk,hl⟩ := coercive hδ ht H G hb
  let z : Candidate E := ((stop x H.cont,stop y G.cont),(K,L),T)
  have hz : z ∈ allowed p q δ B :=
    ⟨⟨⟨H.control (mul_le_mul_of_nonneg_left hk (by norm_num)),
         G.control (mul_le_mul_of_nonneg_left hl (by norm_num))⟩,
       ⟨⟨⟨H.nonneg,hk⟩,⟨G.nonneg,hl⟩⟩,⟨ha,hb'⟩⟩⟩,
      H.congr (stop_eq H.cont),G.congr (stop_eq G.cont)⟩
  refine ⟨z,hz,?_⟩
  have hh : potential δ z.1.1 z.1.2 = potential δ x y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht'
    simp only [z,stop_eq H.cont ht',stop_eq G.cont ht']
  rw [score,cost,hh]
  rfl

theorem exists_best [ProperSpace E] (hδ : 0 < δ) (h : 0 < ‖p‖^2+‖q‖^2) :
    ∃ T K L x y, Best p q δ T K L x y := by
  let B := cost δ 1 (‖p‖^2/2) (‖q‖^2/2) (fun t => t • p) (fun t => t • q)
  have hB : 0 < B := cost_positive hδ one_pos (straight p) (straight q)
  obtain ⟨w,hw,he⟩ := enter hδ one_pos (straight p) (straight q) (le_refl B)
  obtain ⟨z,hz,hmin⟩ := (allowed_compact p q hδ hB).exists_isMinOn ⟨w,hw⟩
    (score_cont h hδ hB)
  refine ⟨z.2.2,z.2.1.1,z.2.1.2,z.1.1,z.1.2,allowed_time h hB hz,
    hz.2.1,hz.2.2,z.1.1.continuous,z.1.2.continuous,?_⟩
  intro S K L x y hs H G
  change score δ z ≤ _
  rcases le_total (cost δ S K L x y) B with hb|hb
  · obtain ⟨u,hu,hu'⟩ := enter hδ hs H G hb
    exact (hmin hu).trans_eq hu'
  · exact ((hmin hw).trans_eq he).trans hb

end Variational

end ThreeBody
