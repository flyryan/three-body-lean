import ExitSignsProduct

/-! A root isolated from both other quadratics has all four nonsquares. -/
namespace Three.ExitSigns
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip ExitForce
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


/-- A zero of exactly the first factor and of multiplicity one. -/
def single (a b c d e f : K) :=
  ∃ α : K,(α+a)^2+b=0 ∧ α+a≠0 ∧ (α+c)^2+d≠0 ∧ (α+e)^2+f≠0

variable {A B C T : ℝ}

lemma avoids (k : ℝ →+* K) (p : 0 < B) {α : K} (q : α^2= -k B)
    (d : A≠C ∨ B≠T) : (α-k A+k C)^2+k T≠0 := by
  intro h
  by_cases z : A=C
  · subst C
    rw [sub_add_cancel,q,neg_add_eq_zero] at h
    exact d.resolve_left (not_not.mpr rfl) (k.injective h)
  have n:=sub_ne_zero.mpr (Ne.symm z)
  have w:=(map_ne_zero k).mpr n
  apply nonreal k p q ((B-T-(C-A)^2)/(2*(C-A)))
  rw [map_div₀,map_mul,map_ofNat,map_sub,map_sub,map_pow]
  apply (eq_div_iff (mul_ne_zero two_ne_zero w)).mpr
  simp only [map_sub]
  linear_combination h-q

lemma isolate [IsAlgClosed K] {F G : ℝ} (k : ℝ →+* K) (p : 0 < B)
    (l : A≠C ∨ B≠T) (r : A≠F ∨ B≠G) : single (k A) (k B) (k C) (k T) (k F) (k G) := by
  obtain ⟨α,q⟩:=IsAlgClosed.exists_pow_nat_eq (-k B) (show 0<2 by decide)
  refine ⟨α-k A,?_,?_,avoids k p q l,avoids k p q r⟩
  · rw [sub_add_cancel,q,neg_add_cancel]
  · rw [sub_add_cancel]; simpa using nonreal k p q 0

omit [CharZero E] in
lemma lone (m : Param i s j) (p : single a b c d e f)
    (q : r^2=normSq s (i a) (i b)) : r ∉ j.fieldRange := by
  obtain ⟨α,l,n,_,_⟩:=p
  simpa only [div_one] using nonsquare (x:=1) (t:=1) m l n (by simp) q (by simp) one_ne_zero

end
end Three.ExitSigns
