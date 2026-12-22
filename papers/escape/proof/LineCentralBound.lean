import LineCentralBase

/-! The individual orders are all strictly below one at any positive Euler root. -/
namespace Three.LineCentral
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c t : ℝ} {w : ℚ}
  {U V : K} {F X A : Fin (n+1) → E} {k : ℝ →+* K}


theorem low (l : Charts P.i D s)
    (r : ListEq P.i D s (k a) (k b) (k c) X A F)
    (m : avg F=form P.i s (k a) (k b) (k c) (w:K) U V)
    (g : Root a b c t)
    (u : LineTame.Data P (logD D (s-P.i (k t))) (s-P.i (k t))) :
    ∃ q : Fin (n+1) → ℚ,
      (∀ j, Value P ((s-P.i (k t))*ratio D (X j)) (q j:K) ∧ q j < 1) ∧
      slope a b c t*((avg q : ℚ):ℝ) =
        LineBalance.first a b c t + 3*(w:ℝ)*(a+c)/(1+t)^3 := by
  have o := (map_ne_zero k).mpr g.ratio.ne'
  have p := (map_ne_zero k).mpr (add_pos zero_lt_one g.ratio).ne'
  rw [map_add,map_one] at p
  obtain ⟨q,bnd,h⟩ := LineEuler.at_place l r m u o p (central g k)
  refine ⟨q,fun j => ⟨bnd j,?_⟩,pull k h⟩
  have step : D (s-P.i (k t))=1 := by rw [l.law.sub,l.step,l.fixed,sub_zero]
  have along : Along (below P k) D s (X j) (A j) (F j) a b c t :=
    ⟨l.law,step,u.nz,transfer (point_of_shift u.vanish),subquiet u.quiet k,r j⟩
  have hq : Value (below P k) ((s-(below P k).i t)*ratio D (X j)) (q j:ℝ) := by
    apply transfer
    rw [map_ratCast]
    exact bnd j
  exact_mod_cast along.low g hq

theorem strict (l : Charts i D s) (r : ListEq i D s (k a) (k b) (k c) X A F)
    (m : avg F=form i s (k a) (k b) (k c) (w:K) U V)
    (g : Root a b c t) :
    ∃ q : ℚ, q < 1 ∧ slope a b c t*(q:ℝ) =
      LineBalance.first a b c t + 3*(w:ℝ)*(a+c)/(1+t)^3 := by
  obtain ⟨P,rfl,u⟩ := l.place (k t)
  obtain ⟨q,bnd,h⟩ := low l r m g u
  exact ⟨avg q,less fun j => (bnd j).2,h⟩

end
end Three.LineCentral
