module

public import Tern.Barrier

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Dune Moor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j k l r : ι} {t h s C D : ℝ} {b:Bool} {π:Equiv.Perm ι}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w : ℝ→V ℝ} {X Y Z A B W N : V ℝ}

variable {T:ℝ} {a f g:ℝ→ℝ}

lemma back_from_infinity (hT:0<T)
    (d:∀ s≥T,HasDerivAt f (g (s^3)) (s^3))
    (w:∀ s≥T,HasDerivAt g (a (s^3)) (s^3))
    (p:∀ s≥T, |a (s^3)| ≤ D/(3*s^7))
    (l:Tendsto (fun s:ℝ=>f (s^3)) atTop (𝓝 0)):
    ∀ s≥T,|f (s^3)| ≤ (3*D/4)/s:=by
  have z (s) (r:T≤s):HasDerivAt (fun t:ℝ=>g (t^3)) (3*s^2*a (s^3)) s:=by
    have h : HasDerivAt (fun t:ℝ=>t^3) (3*s^2) s:=by simpa using (hasDerivAt_id' s).fun_pow 3
    exact (w s r).scomp (h:=fun t:ℝ=>t^3) s h
  have e (s) (r:T≤s) : |3*s^2*a (s^3)|≤D/s^5:=by
    have hs:=hT.trans_le r
    rw [abs_mul,abs_of_pos (show 0<3*s^2 by positivity)]
    exact (mul_le_mul_of_nonneg_left (p s r) (by positivity : 0≤3*s^2)).trans
      (le_of_eq (by field_simp))
  intro s hs
  have v:=scalar_barrier (g:=fun t:ℝ=>g (t^3)) hT d z
    (fun t ht=>by rw [neg_div];exact (abs_le.mp (e t ht)).1) l s hs
  have n:=scalar_barrier (f:=fun t=>-f t) (g:=fun t:ℝ=>-g (t^3))
    (a:=fun t=>-(3*t^2*a (t^3))) (D:=D) hT
    (fun t ht=>(d t ht).neg) (fun t ht=>(z t ht).neg)
    (fun t ht=>by rw [neg_div]; exact neg_le_neg (abs_le.mp (e t ht)).2)
    (by simpa only [neg_zero] using l.neg) s hs
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma match_edge (hT:0<T)
    (d:∀ s≥T,HasDerivAt x (y (s^3)) (s^3))
    (w:∀ s≥T,HasDerivAt y (z (s^3)) (s^3))
    (p:∀ s≥T, ‖z (s^3)‖ ≤ D/(3*s^7))
    (l:Tendsto (fun s:ℝ=>x (s^3)) atTop (𝓝 0)) (hd:0≤D):
    ∀ s≥T,‖x (s^3)‖ ≤ (3*D/4)/s:=by
  intro s hs
  have h:=hT.trans_le hs
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Real.norm_eq_abs]
  refine back_from_infinity (f:=fun t=>x t j) (g:=fun t=>y t j) (a:=fun t=>z t j)
    hT (fun t r=>hasDerivAt_pi.mp (d t r) j) (fun t r=>hasDerivAt_pi.mp (w t r) j)
      ?_ (tendsto_pi_nhds.mp l j) s hs
  exact fun t r=>(norm_le_pi_norm (z (t^3)) j).trans (p t r)

lemma defect_deriv (h:HasDerivAt q (v t) t) (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool) (l r:ι):
    HasDerivAt (fun s=>defect π Z b (q s) l r) (defect π Z b (v t) l r) t:=by
  have h' (i j:ι):HasDerivAt (fun s=>q s j-q s i) (v t j-v t i) t:=
    (hasDerivAt_pi.mp h j).sub (hasDerivAt_pi.mp h i)
  exact (h' l r).sub ((linearMove Z b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (h' (π l) (π r)))

end Tern
