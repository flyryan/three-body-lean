module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! A local ordered field of smooth functions. Functions are identified along
an ultrafilter tending to a fixed real instant and ignoring countable sets.
This gives a field, without any appeal to the analytic ODE theorem. -/
@[expose] public section
noncomputable section
namespace Tilt
open Filter Set Topology

structure Clock where
  instant : ℝ
  U : Ultrafilter ℝ
  near : (U : Filter ℝ) ≤ 𝓝 instant
  omit_countable : ∀ s : Set ℝ, s.Countable → ∀ᶠ t in (U : Filter ℝ), t ∉ s

namespace Clock

theorem exists_at (u : ℝ) : ∃ C : Clock, C.instant = u := by
  let f : Filter ℝ :=
    { sets := {s | ∃ T ∈ 𝓝 u, (T \ s).Countable}
      univ_sets := ⟨univ,univ_mem,by simp⟩
      sets_of_superset := by
        intro S R a b
        obtain ⟨T,hT,h⟩ := a
        refine ⟨T,hT,h.mono ?_⟩
        intro z hz
        exact ⟨hz.1, fun e => hz.2 (b e)⟩
      inter_sets := by
        intro S R a b
        obtain ⟨T,hT,h⟩ := a
        obtain ⟨W,hW,k⟩ := b
        refine ⟨T ∩ W,inter_mem hT hW,(h.union k).mono ?_⟩
        rintro x ⟨⟨xt,xw⟩,xn⟩
        exact or_iff_not_imp_left.mpr fun z => ⟨xw, fun r => z ⟨xt,fun s => xn ⟨s,r⟩⟩⟩ }
  have : f.NeBot := by
    rw [neBot_iff]
    intro e
    have he : ∅ ∈ f := by rw [e]; exact mem_bot
    obtain ⟨T,hT,h⟩ := he
    rw [sdiff_empty] at h
    obtain ⟨O,ho,op,uo⟩ := mem_nhds_iff.mp hT
    obtain ⟨z,hi,hz⟩ := (h.dense_compl ℝ).inter_open_nonempty O op ⟨u,uo⟩
    exact hz (ho hi)
  have sub : f ≤ 𝓝 u := fun S hS => ⟨S,hS,by simp⟩
  refine ⟨⟨u,Ultrafilter.of f,(Ultrafilter.of_le f).trans sub,?_⟩,rfl⟩
  intro S h
  apply Ultrafilter.of_le f
  exact ⟨univ,univ_mem,h.mono fun _ a => by simpa using a.2⟩

variable (C : Clock)

abbrev atU := (C.U : Filter ℝ)
abbrev Base := Germ C.atU ℝ

theorem frequent {p : ℝ → Prop} (e : ∀ᶠ t in C.atU, p t) :
    ∀ᶠ t in C.atU, ∃ᶠ v in 𝓝[≠] t, p v := by
  let S : Set ℝ := {t | p t}
  filter_upwards [e,C.omit_countable _ (countable_setOfPred_isolated_right_within (s:=S))]
    with t ht h
  have : (𝓝[S ∩ Ioi t] t).NeBot := neBot_iff.mpr fun g => h ⟨ht,g⟩
  have a : ∀ᶠ v in 𝓝[S ∩ Ioi t] t, p v := by
    filter_upwards [self_mem_nhdsWithin] with v hv using hv.1
  exact a.frequently.filter_mono (nhdsWithin_mono _ fun _ hv => ne_of_gt hv.2)

theorem deriv_agree {f g : ℝ → ℝ} (h : (↑f : C.Base) = ↑g)
    (hf : ∀ᶠ t in C.atU, DifferentiableAt ℝ f t)
    (hg : ∀ᶠ t in C.atU, DifferentiableAt ℝ g t) :
    (↑(deriv f) : C.Base) = ↑(deriv g) := by
  apply Germ.coe_eq.mpr
  filter_upwards [C.frequent (Germ.coe_eq.mp h),hf,hg] with t ht a b
  have hz : deriv (f-g) t = 0 := deriv_zero_of_frequently_const
    (ht.mono fun _ et => sub_eq_zero.mpr et)
  exact sub_eq_zero.mp ((a.hasDerivAt.sub b.hasDerivAt).deriv.symm.trans hz)

end Clock
end Tilt
