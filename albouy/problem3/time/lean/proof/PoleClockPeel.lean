import PoleClockBalance

/-! Reduction of higher poles and the remaining term at a simple pole. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O : Set E} {f g : ℝ × E → ℝ} {x : E}


theorem Fraction.near (a : Fraction O x f) (k : x ∈ O) :
    ∀ᶠ y in 𝓝 x, Fraction O y f := by
  obtain ⟨u,v,p,q,r,rfl⟩ := a
  filter_upwards [(q.front _ k).continuousAt.eventually_ne r]
    with y b using ⟨u,v,p,q,b,rfl⟩

namespace Field
variable {A : Field E} {H J : ℝ × E → ℝ} {n : ℕ}

theorem Scaled.smaller (k : x ∈ A.O) (p : Fraction A.O x H) (e : A.Scaled (n+2) H x) :
    ∃ J, Fraction A.O x J ∧ A.Scaled (n+1) J x := by
  obtain ⟨J,q,a⟩ := p.tail k
  have g : H =ᶠ[𝓝 ((0:ℝ),x)] fun w => (fun _ : E => (0:ℝ)) w.2 + w.1 * J w := by
    have m : ∀ᶠ y in 𝓝 x, front H y = 0 := by
      filter_upwards [A.op.eventually_mem k,p.near k,e.local] with _ b c d using d.higher b c
    filter_upwards [a,continuousAt_snd.eventually m] with w l r
    exact l.trans (congrArg (fun u => u+w.1*J w) r)
  refine ⟨J,q,?_⟩
  filter_upwards [e,g.eventuallyEq_nhds,(q.analytic k).eventually_analyticAt] with w r l d
  intro t
  have u := A.advance l (differentiableAt_const _) d.differentiableAt
  have b := r t
  have Z : fderiv ℝ (fun _ : E => (0:ℝ)) w.2 = 0 :=
    (hasFDerivAt_const (𝕜:=ℝ) (c:=(0:ℝ)) w.2).fderiv
  simp only [u,l.self_of_nhds,slope,Z,zero_apply,zero_add,
    Nat.cast_add,Nat.cast_ofNat,pow_succ] at b ⊢
  apply mul_left_cancel₀ t.ne'
  unfold act at b ⊢
  push_cast
  linear_combination b

theorem Scaled.leftover (k : x ∈ A.O) (p : Fraction A.O x H)
    (e : A.Scaled 1 H x)
    (a : H =ᶠ[𝓝 ((0:ℝ),x)] fun w => front H w.2 + w.1 * J w) (q : Fraction A.O x J) :
    ∀ᶠ w in 𝓝 ((0:ℝ),x), 0 < w.1 → A.act J w =
      1 - A.a w * A.ρ w.2 - w.1 * fderiv ℝ A.ρ w.2 (A.B w) := by
  have g : H =ᶠ[𝓝 ((0:ℝ),x)] fun w => A.ρ w.2 + w.1 * J w := by
    have m : ∀ᶠ y in 𝓝 x, front H y = A.ρ y := by
      filter_upwards [A.op.eventually_mem k,p.near k,e.local] with _ b c d using d.first b c
    filter_upwards [a,continuousAt_snd.eventually m] with w l r
    exact l.trans (congrArg (fun u => u+w.1*J w) r)
  filter_upwards [e,g.eventuallyEq_nhds,(q.analytic k).eventually_analyticAt,
    continuousAt_snd.eventually (A.op.eventually_mem k)] with w r l d m
  intro t
  have u := A.advance l (A.an _ m).differentiableAt d.differentiableAt
  have b := r t
  rw [u,l.self_of_nhds,A.fixed _ m,Nat.cast_one,pow_one] at b
  apply mul_left_cancel₀ t.ne'
  linear_combination b

end Field

end
end Three.PoleClock
