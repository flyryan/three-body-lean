module

public import Tern.Decay

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Dune Moor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j k l r : ι} {t h s C D : ℝ} {b:Bool} {π:Equiv.Perm ι}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w : ℝ→V ℝ} {X Y Z A B W N : V ℝ}

lemma Twins.reverse (d:Twins m u o i j k π b): Function.Involutive π:=by
  intro l
  rcases d.all l with h|h|h|h
  · rw [h,d.start]
    split
    · rw [d.finish,ite_eq_left ‹_›]
    rw [d.start,ite_eq_right ‹_›]
  · rw [h,d.finish]
    split
    · rw [d.start,ite_eq_left ‹_›]
    rw [d.finish,ite_eq_right ‹_›]
  · rw [h,d.left,d.right]
  rw [h,d.right,d.left]

variable [Fintype ι] {T:ℝ}

lemma permanent (p:Physical m I q v) (a:Ray m I π Z b q o i T)
    (e:Aligned π Z b q o i) (g:∀ l,m (π l)=m l):
    ∀ t∈I,Linked π Z b (q t) ∧ Linked π Z b (v t):=by
  let s:=T+1
  have hs:T<s:=lt_add_one T
  have u:=a.domain s hs.le
  have w:=a.equal p e
  refine p.propagate u o g (fun l r=>sub_eq_zero.mp (w s hs.le r l)) ?_
  intro l r
  have h:HasDerivAt (fun t:ℝ=>t^3) (3*s^2) s:=by simpa using (hasDerivAt_id' s).fun_pow 3
  have d:= (defect_deriv (v:=v) (p.first _ u) π Z b r l).scomp (h:=fun t:ℝ=>t^3) s h
  have k:((fun t=>defect π Z b (q t) r l) ∘ (fun t:ℝ=>t^3)) =ᶠ[𝓝 s] (fun _=>0):=by
    filter_upwards [le_mem_nhds hs] with t h
    exact w t h r l
  have y:=d.unique ((hasDerivAt_const s (0:V ℝ)).congr_of_eventuallyEq k)
  have n:0<s:=(zero_lt_one.trans_le a.low).trans hs
  exact sub_eq_zero.mp ((smul_eq_zero.mp y).resolve_left (by positivity))

theorem solution (d:Quad u o i j k) (p:Skiff.Study m I q v u):
    ∃ Z:V ℝ,∃ b:Bool,∃ π:Equiv.Perm ι,
      Z ⬝ᵥ Z=1 ∧ Twins m u o i j k π b ∧
      ∀ t∈I,Linked π Z b (q t) ∧ Linked π Z b (v t):=by
  obtain ⟨Z,W,N,b,π,a,g,e⟩:=at_infinity d p
  obtain ⟨T,r⟩:=ray_exists p.toExterior g e a
  exact ⟨Z,b,π,a.toView.line,g,permanent p.run r e g.weights⟩

end Tern
