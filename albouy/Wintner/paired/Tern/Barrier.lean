module

public import Tern.Estimates

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Dune Moor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j k l r : ι} {t h s C D : ℝ} {b:Bool} {π:Equiv.Perm ι}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w : ℝ→V ℝ} {X Y Z A B W N : V ℝ}

variable {T:ℝ} {a f g : ℝ→ℝ}

lemma grows (h:∀ s≥T,∃ v:ℝ,HasDerivAt f v s ∧ 0≤v):
    MonotoneOn f (Ici T):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun t ht=>(h t ht).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun t ht=>(h t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
  intro t ht
  obtain ⟨v,p,q⟩:=h t (interior_subset ht)
  rwa [p.deriv]

/-- A function vanishing at infinity whose derivative is a positive weight
times a nondecreasing function cannot be negative anywhere on this ray. -/
lemma barrier (d:∀ s≥T,HasDerivAt f (3*s^2*g s) s)
    (w:∀ s≥T,∃ v:ℝ,HasDerivAt g v s ∧ 0≤v)
    (e:Tendsto f atTop (𝓝 0)) : ∀ s≥T,0≤f s:=by
  have b:=grows w
  have z:∀ s≥T,g s≤0:=by
    intro s hs
    by_contra! h
    have a:∀ᶠ t in atTop,HasDerivAt f (3*t^2*g t) t:=
      (eventually_ge_atTop T).mono (fun t ht=>d t ht)
    have j:∀ᶠ t in atTop,g s≤3*t^2*g t:=by
      filter_upwards [eventually_ge_atTop s,eventually_ge_atTop (1:ℝ)] with t ht u
      have r:g s≤g t:=b hs (hs.trans ht) ht
      exact r.trans (le_mul_of_one_le_left (h.le.trans r) (by nlinarith))
    obtain ⟨C,p⟩:=Harbor.integrate_low (y₁:=fun t=>3*t^2*g t) a j
    have m:∀ᶠ t in atTop,1≤f t:=by
      filter_upwards [p,eventually_ge_atTop ((1-C)/g s)] with t h₁ h₂
      linarith [(div_le_iff₀' h).mp h₂]
    exact (by norm_num : ¬(1:ℝ)≤0) (ge_of_tendsto e m)
  have a:MonotoneOn (fun t=>-f t) (Ici T):=by
    apply grows
    intro s hs
    exact ⟨_,(d s hs).neg,neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (z s hs))⟩
  intro s hs
  exact le_of_tendsto e ((eventually_ge_atTop s).mono fun t ht=>
    neg_le_neg_iff.mp (a hs (hs.trans ht) ht))

lemma scalar_barrier (hT:0<T) (d:∀ s≥T,HasDerivAt f (g s) (s^3))
    (w:∀ s≥T,HasDerivAt g (a s) s)
    (p:∀ s≥T, -D/s^5 ≤ a s)
    (l:Tendsto (fun s:ℝ=>f (s^3)) atTop (𝓝 0)) :
    ∀ s≥T,0≤(3*D/4)/s+f (s^3):=by
  refine barrier (g:=fun s=> -(D/4)/s^4+g s) ?_ ?_ ?_
  · intro s hs
    have h:=hT.trans_le hs
    have x:HasDerivAt (fun t:ℝ=>(3*D/4)/t) (-(3*D/4)/s^2) s:=by
      convert (hasDerivAt_const s (3*D/4)).div (hasDerivAt_id' s) h.ne' using 1
      ring
    have y:HasDerivAt (fun t:ℝ=>f (t^3)) (g s * (3*s^2)) s:=by
      simpa only [Function.comp_def,Nat.cast_ofNat,Nat.reduceSub,mul_one] using
        (d s hs).comp (h:=fun t:ℝ=>t^3) s ((hasDerivAt_id' s).pow 3)
    convert x.add y using 1
    field_simp
  · intro s hs
    have h:=hT.trans_le hs
    have x:HasDerivAt (fun t:ℝ=> -(D/4)/t^4) (D/s^5) s:=by
      convert (hasDerivAt_const s (-(D/4))).div ((hasDerivAt_id' s).pow 4)
        (pow_pos h 4).ne' using 1
      norm_num
      field_simp
    exact ⟨_,x.add (w s hs),by have n:=p s hs; rw [neg_div] at n;linarith⟩
  simpa only [add_zero] using (Harbor.fall (3*D/4)).add l

end Tern
