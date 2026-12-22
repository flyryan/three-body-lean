import ExitRareLeading

/-! Frequent zeros give a full identity, also on each displaced branch. -/
namespace Three.ExitRare
noncomputable section
open Filter Topology Asymptotics LogShear Real
variable {p : FormalMultilinearSeries ℝ (ℝ×ℝ) ℝ} {f : ℝ×ℝ → ℝ}
  {w : ℝ→ℝ} {F : ℝ→ℝ→ℝ} {P Q : ℝ→ℝ} {s : ℝ}

theorem translate (a : AnalyticAt ℝ f 0) (e : ∃ᶠ t in atTop, f (sample t 0)=0)
    (s : ℝ) : ∀ᶠ t in atTop, f (sample t s)=0 := by
  obtain ⟨p,h⟩ := a
  obtain ⟨v,r,q⟩:=select e
  have terms : ∀ n,∀ y,p n (fun _=>slope y)=0 :=
    fun n=>Nat.strong_induction_on n (vanish h r q)
  filter_upwards [(near s).eventually h.eventually_hasSum] with t z
  rw [zero_add] at z
  apply z.unique
  have w : (fun n => p n (fun _ => sample t s))=0 := by
    funext n
    rw [scale_term,terms n (t+s),mul_zero]
    rfl
  rw [w]
  exact hasSum_zero


theorem represented (a : LogShear.represented F)
    (e : ∃ᶠ t in atTop,F 0 t=0) (s : ℝ) : ∀ᶠ t in atTop,F s t=0 := by
  obtain ⟨n,g,h,l⟩:=a
  have v : ∃ᶠ t in atTop,g (sample t 0)=0 := by
    apply (e.and_eventually (l 0)).mono
    rintro t ⟨p,q⟩
    rw [q,p,mul_zero]
  filter_upwards [l s,translate h v s] with t j k
  rw [j] at k
  exact (mul_eq_zero.mp k).resolve_left (pow_ne_zero _ (exp_pos _).ne')

end
end Three.ExitRare
