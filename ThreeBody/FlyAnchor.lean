module

public import ThreeBody.EscapeExample
public import ThreeBody.EscapePairData

/-! # Strict escape conditions that persist at every later time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

def reserve (p : Phase) := drift p - 60 / height p

structure Anchor (d : ℝ) (p : Phase) : Prop where
  tall : 10000 < height p
  distant : 200 < d * height p
  margin : 1/4 < reserve p
  short : length p < 50
  energy_lt : energy p < -1/30

lemma height_cont : Continuous height := Complex.imCLM.continuous.comp
  (show Continuous outer by unfold outer; fun_prop)

lemma drift_cont : Continuous drift := Complex.imCLM.continuous.comp
  (show Continuous speed by unfold speed; fun_prop)

lemma size_cont : Continuous length := by unfold length root; fun_prop

lemma Anchor.up (H : Anchor d p) : 1/4 < drift p := by
  have hh : 0 < height p := lt_trans (by norm_num) H.tall
  exact H.margin.trans_le (sub_le_self _ (by positivity : 0 ≤ 60/height p))

lemma Anchor.leaves (H : Anchor d p) (hf : defect p = 1) : Leaving p :=
  ⟨H.tall.le,H.up,H.short,H.energy_lt,hf⟩

lemma Anchor.valid (H : Anchor d p) : p ∈ domain := by
  have hh : 0 < height p/2 := by linarith only [H.tall]
  have hw := sides (p := p) ⟨H.tall.le,by linarith only [H.short]⟩
  exact ⟨hh.trans_le hw.1,hh.trans_le hw.2⟩

lemma Anchor.open_at (H : Anchor d p) : ∀ᶠ q in 𝓝 p, Anchor d q := by
  have hh : 0 < height p := lt_trans (by norm_num) H.tall
  have hc : ContinuousAt reserve p := drift_cont.continuousAt.sub
    (continuousAt_const.div height_cont.continuousAt hh.ne')
  filter_upwards [height_cont.continuousAt.eventually (lt_mem_nhds H.tall),
    (height_cont.const_mul d).continuousAt.eventually (lt_mem_nhds H.distant),
    hc.eventually (lt_mem_nhds H.margin),
    size_cont.continuousAt.eventually (gt_mem_nhds H.short),
    (energy_cont H.valid).eventually (gt_mem_nhds H.energy_lt)] with q h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

lemma Run.reserve_le (H : Run z T) (G : Leaving (z 0)) (ht : t ∈ Icc 0 T) :
    reserve (z 0) ≤ reserve (z t) := by
  apply Escape.increasing (f := reserve ∘ z) ht.1
  intro s hs
  have hi := Icc_subset_Icc_right ht.2 hs
  exact H.saved hi (H.far G hi) (H.stay G hi)

lemma Run.anchor (H : Run z T) (hd : 0 < d) (H₀ : Anchor d (z 0))
    (hf : defect (z 0) = 1) (ht : t ∈ Icc 0 T) : Anchor d (z t) := by
  have G := H₀.leaves hf
  have hh := H.higher G ht
  exact ⟨H₀.tall.trans_le hh,H₀.distant.trans_le (mul_le_mul_of_nonneg_left hh hd.le),
    H₀.margin.trans_le (H.reserve_le G ht),(H.bound_pair G ht).2,
    (H.energy_eq ht).trans_lt H₀.energy_lt⟩

lemma Anchor.close (H : Anchor d p) (hd : 0 < d) : near d p :=
  near_of_high hd H.distant ⟨H.tall.le,by linarith only [H.short]⟩

end ThreeBody.Release.Escape.Lift
