module

public import ThreeBody.SpatialClock
public import ThreeBody.CompactFlow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Compact sets of admissible states and continuity of the augmented flow -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

open Metric
attribute [local fun_prop] b₁_continuous b₂_continuous b₃_continuous
attribute [local fun_prop] r₁_continuous r₂_continuous r₃_continuous vol_continuous

lemma energy_cont (M : Masses) (e : ℝ) : Continuous (K M e) := by
  unfold K d₁ d₂ d₃
  fun_prop

lemma valid_closed (M : Masses) (e : ℝ) : IsClosed {p | Valid M e p} := by
  have hc : Continuous closure := by
    have hq : Continuous Q := by
      change Continuous (fun u : U => Lmap u u)
      fun_prop
    unfold closure
    fun_prop
  have hf : Continuous fiber := by
    have hj : Continuous J := Jmap.continuous
    unfold fiber
    fun_prop
  have hg : Continuous gauge := (b₁_continuous.add b₂_continuous).add b₃_continuous
  have h := (isClosed_eq (energy_cont M e) (continuous_const (y := 0))).inter
    ((isClosed_eq hc (continuous_const (y := 0))).inter
    ((isClosed_eq hf (continuous_const (y := 0))).inter
    (isClosed_eq hg (continuous_const (y := 0)))))
  convert h using 1
  exact Set.ext (fun p => ⟨fun hp => ⟨hp.energy,hp.closed,hp.horizontal,hp.balanced⟩,
    fun hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩⟩)

def corridor (M : Masses) (e a b : ℝ) :=
  closedBall (0:Phase) b ∩ ({p | a ≤ R p} ∩ {p | Valid M e p})

lemma corridor_compact (M : Masses) (e a b : ℝ) : IsCompact (corridor M e a b) :=
  (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const R_continuous).inter (valid_closed _ _))

def augmented (M : Masses) (e : ℝ) (x : Phase × ℝ) :=
  (flow M e x.1,tick M e x.1)

def augmentedSafe (x : Phase × ℝ) := 0 < R x.1

lemma augmented_smooth (M : Masses) (e : ℝ) (x : Phase × ℝ) (hx : augmentedSafe x) :
    ContDiffAt ℝ 1 (augmented M e) x :=
  ((flow_smooth M e hx).comp x contDiffAt_fst).prodMk
    ((tick_smooth M e hx).comp x contDiffAt_fst)

lemma augmented_near (x : Phase × ℝ) (hx : augmentedSafe x) :
    ∀ᶠ y in 𝓝 x, augmentedSafe y :=
  ((R_continuous.comp continuous_fst).continuousAt (x := x)).eventually (lt_mem_nhds hx)

def segment (M : Masses) (e : ℝ) (z : ℝ → Phase) (s t : ℝ) :=
  (z (s+t),clock M e z (s+t) - clock M e z s)

lemma segment_zero (M : Masses) (e : ℝ) (z : ℝ → Phase) (s : ℝ) :
    segment M e z s 0 = (z s,0) := by simp [segment]

lemma extend_piece {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ → A} {g : ℝ → ℝ} {F : A → A} {G : A → ℝ} {P : A → Prop}
    (hf : ∀ t, P (f t) ∧ HasDerivAt f (F (f t)) t)
    (hg : ∀ t, HasDerivAt g (G (f t)) t) (s T : ℝ) :
    FlowPiece (fun x : A × ℝ => (F x.1,G x.1)) (fun x => P x.1) T
      (fun t => (f (s+t),g (s+t)-g s)) :=
  fun u _ => ⟨(hf (s+u)).1,HasDerivAt.prodMk ((hf (s+u)).2.comp_const_add s u)
    (((hg (s+u)).comp_const_add s u).sub_const (g s))⟩

lemma Run.augmented_piece (H : Run M e z) (s T : ℝ) :
    FlowPiece (augmented M e) augmentedSafe T (segment M e z s) :=
  extend_piece (F := flow M e) (G := tick M e) (P := fun p => 0 < R p)
    (f := z) H.full H.clock_deriv s T

end ThreeBody.Space
