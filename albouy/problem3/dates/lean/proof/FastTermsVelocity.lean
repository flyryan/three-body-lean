import FastTermsSum

/-! Motion of all terms and the effect of clearing a common power. -/
namespace Three.FastTerms
noncomputable section
open Filter Topology Set PoleClock FastTurn PoleChart RealPhase RealPhase.Data FastSlide FastFlow FastRow
variable {m : Data} {S : Set Snapshot} {c d : ℝ} {J : Set ℝ} {M N : Span}
variable {F G P Q : Signal} {v u : ℝ → ℝ} {g : Phase}


theorem SumOf.velocity (h : SumOf m c J M F P) (B : Window m S) (x : Core) (j : x ∈ B.A.O) :
    ∀ᶠ w in 𝓝 ((0:ℝ),x), 0 < w.1 →
      ∀ t ∈ J, HasDerivAt (fun r => F (B.read (step B.A c w r)) (t+r))
        (P (B.read w) t) 0 := by
  induction h with
  | @atom f v u _ a =>
    filter_upwards [B.tracks f x j] with w q s t h
    have dv : HasDerivAt (fun r => v (t+r)) (u t) 0 := by
      have i := (hasDerivAt_id' (0:ℝ)).const_add t
      have k : HasDerivAt v (u t) (t + 0) := by rw [add_zero]; exact a t h
      simpa only [Function.comp_def,one_mul,mul_one] using k.comp 0 i
    have hm := (q s c).mul dv
    rw [FastSlide.start,add_zero] at hm
    exact hm
  | plus _ _ a b =>
    filter_upwards [a,b] with w i k r t y
    exact (i r t y).add (k r t y)


theorem clear {f g h : ℝ → ℝ} {r : ℝ} (s : Rate f g d 0) (u : HasDerivAt h r 0) :
    Rate (fun t => h t * f t) (fun t => h t * g t) d 0 := by
  obtain ⟨x,y,a,b,k⟩ := s
  refine ⟨_,_,u.mul a,u.mul b,?_⟩
  linear_combination h 0 ^ 2 * k

theorem adjust {f g a b : ℝ → ℝ} (s : Rate f g d 0) (u : f =ᶠ[𝓝 0] a) (v : g =ᶠ[𝓝 0] b) :
    Rate a b d 0 := by
  obtain ⟨x,y,p,q,i⟩ := s
  exact ⟨x,y,p.congr_of_eventuallyEq u.symm,q.congr_of_eventuallyEq v.symm,by
    rw [←u.eq_of_nhds,←v.eq_of_nhds]; exact i⟩

end
end Three.FastTerms
