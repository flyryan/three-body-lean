module

public import ThreeBody.SpatialSideLevels

/-! # Substitution and differentiation on a neighborhood of launch -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

variable {a b c d : Trace} {m n : ℕ}

lemma Regular.congr (h : Regular n a) (he : a =ᶠ[𝓝 0] b) : Regular n b := by
  intro i hi
  filter_upwards [h i hi, eventually_eventually_nhds.mpr (he.iteratedDeriv i)] with t ht ht'
  exact ht.congr_of_eventuallyEq (EventuallyEq.symm ht')

lemma Regular.same (h : Regular n a) : Same n a a :=
  ⟨h,h,fun _ _ => rfl⟩

lemma regular_of_smooth (h : Signal.SmoothAt a 0) (n : ℕ) : Regular n a :=
  fun i _ => h i

lemma Same.symm (h : Same n a b) : Same n b a :=
  ⟨h.right,h.left,fun i hi => (h.jets i hi).symm⟩

lemma Same.trans (h : Same n a b) (k : Same n b c) : Same n a c :=
  ⟨h.left,k.right,fun i hi => (h.jets i hi).trans (k.jets i hi)⟩

theorem Same.congr (h : Same n a b) (ha : a =ᶠ[𝓝 0] c) (hb : b =ᶠ[𝓝 0] d) :
    Same n c d :=
  ⟨h.left.congr ha,h.right.congr hb,fun i hi =>
    (ha.iteratedDeriv_eq i).symm.trans ((h.jets i hi).trans (hb.iteratedDeriv_eq i))⟩

lemma Same.const (n : ℕ) (k : ℝ) : Same n (fun _ => k) (fun _ => k) := by
  induction n generalizing k with
  | zero => exact Same.zero rfl
  | succ n ih =>
    have hh : deriv (fun _ : ℝ => k) = fun _ => 0 :=
      funext (fun x => (hasDerivAt_const x k).deriv)
    apply Same.up _ rfl (Eventually.of_forall fun _ => differentiableAt_const _)
      (Eventually.of_forall fun _ => differentiableAt_const _)
    rw [hh]
    exact ih 0

def Rate (a b : Trace) : Prop := ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt a (b t) t

lemma Rate.eq (h : Rate a b) : deriv a =ᶠ[𝓝 0] b :=
  h.mono (fun _ ht => ht.deriv)

lemma Rate.diff (h : Rate a b) : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ a t :=
  h.mono (fun _ ht => ht.differentiableAt)

lemma Same.next (h : Same (n+1) a b) (ha : Rate a c) (hb : Rate b d) : Same n c d :=
  h.shift.congr ha.eq hb.eq

lemma Same.rise (h : Same n c d) (h₀ : a 0 = b 0) (ha : Rate a c) (hb : Rate b d) :
    Same (n+1) a b := (h.congr ha.eq.symm hb.eq.symm).up h₀ ha.diff hb.diff

end ThreeBody.Space.Sides
