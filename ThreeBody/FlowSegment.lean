module

public import ThreeBody.FlowTube
public import ThreeBody.ContinueTime
public import ThreeBody.DropUnique

/-! # Propagating continuous dependence over two ordinary pieces -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {P : E → Prop} {T S t r d : ℝ} {z w : ℝ → E}

def FlowPiece (F : E → E) (P : E → Prop) (t : ℝ) (z : ℝ → E) :=
  ∀ u ∈ Icc 0 t, P (z u) ∧ HasDerivAt z (F (z u)) u

def Tracked (F : E → E) (P : E → Prop) (z : ℝ → E) (t : ℝ) :=
  ∀ R : E → Prop, (∀ᶠ y in 𝓝 (z t), R y) →
    ∀ᶠ y in 𝓝 (z 0), ∃ w, w 0 = y ∧ FlowPiece F P t w ∧ R (w t)

lemma FlowPiece.prefix (H : FlowPiece F P T z) (ht : t ≤ T) : FlowPiece F P t z :=
  fun u hu => H u ⟨hu.1,hu.2.trans ht⟩

lemma FlowPiece.link (H : FlowPiece F P t z) (G : FlowPiece F P (r-t) w)
    (he : w 0 = z t) : FlowPiece F P r (splice z w t) := by
  intro u hu
  constructor
  · rcases le_total u t with h|h
    · rw [before _ _ h];exact (H u ⟨hu.1,h⟩).1
    rw [after he h]
    exact (G _ ⟨sub_nonneg.mpr h,sub_le_sub hu.2 le_rfl⟩).1
  have hu' : u ∈ Icc 0 (t+(r-t)) := by rw [show t+(r-t) = r by ring];exact hu
  exact splice_derivative hu' he (fun a ha => (H a ha).2) (fun a ha => (G a ha).2)

lemma FlowPiece.same (H : FlowPiece F P t z) (G : FlowPiece F P t w)
    (hs : ∀ x, P x → ContDiffAt ℝ 1 F x) (he : z 0 = w 0) : EqOn z w (Icc 0 t) :=
  unique_regular (fun u hu => (H u hu).2) (fun u hu => (G u hu).2)
    (fun u hu => hs _ (H u hu).1) (fun u hu => hs _ (G u hu).1) he

theorem Tracked.advance (H : FlowPiece F P T z)
    (hs : ∀ x, P x → ContDiffAt ℝ 1 F x) (ht : 0 ≤ t) (hr : r ∈ Icc t T)
    (htk : Tracked F P z t) (α : E → ℝ → E)
    (ha : ∀ᶠ y in 𝓝 (z t), α y 0 = y ∧ FlowPiece F P (r-t) (α y))
    (hc : ContinuousAt (fun y => α y (r-t)) (z t)) : Tracked F P z r := by
  have hz := ha.self_of_nhds
  have hh := (H.prefix (hr.1.trans hr.2)).link hz.2 hz.1
  have he := (H.prefix hr.2).same hh hs (before _ _ ht).symm
    (right_mem_Icc.mpr (ht.trans hr.1))
  rw [after hz.1 hr.1] at he
  intro R hR
  rw [he] at hR
  filter_upwards [htk _ (ha.and (hc.tendsto.eventually hR))] with y hy
  obtain ⟨w,hw,G,⟨h₀,hα⟩,h⟩ := hy
  exact ⟨splice w (α (w t)) t,(before _ _ ht).trans hw,G.link hα h₀,by rwa [after h₀ hr.1]⟩

end ThreeBody.Release
