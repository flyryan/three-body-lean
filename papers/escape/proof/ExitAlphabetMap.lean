import ExitAlphabetData

/-! Apply the same polynomial in any field containing the chosen readings. -/
namespace Three.ExitAlphabet
noncomputable section
open MvPolynomial ExitRate ExitLift ExitSeries LineValue ExitPulse
variable {E K : Type} [Field E] [Field K] {s : E} {D W : E → E} {k : ℝ →+* E}
  {P : LineValue.Point K E} {r : Edge → E} {a b ε : Edge → ℝ}


lemma input_map {L : Type} [Field L] (i : E →+* L) (k : ℝ →+* E) (s : E)
    (r : Edge → E) (a : Edge → ℝ) (l : Slot) :
    i (input k s r a l)=input (i.comp k) (i s) (i ∘ r) a l := by
  rcases l with ⟨j,u⟩
  fin_cases u <;> simp [input,map_inv₀,map_div₀]

lemma transport {L : Type} [Field L] (i : E →+* L) (k : ℝ →+* E) (s : E)
    (r : Edge → E) (a : Edge → ℝ) (p : Expr) :
    i (run k s r a p)=run (i.comp k) (i s) (i ∘ r) a p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [run_C,run_C,RingHom.comp_apply]
  | add p q u v => rw [map_add,map_add,map_add,u,v]
  | mul_X p j u => rw [map_mul,map_mul,map_mul,u,run_X,run_X,input_map]

lemma fixed [CharZero E] (c : Clock k D s) (v : Roots k s r a b) (j : Edge) :
    rigid D s (r j) := by
  apply rigid.sqrt _ (v.live j)
  rw [v.square,normSq,sq]
  have h:=(ExitRate.time D s).add (constants s (c.real (a j)))
  exact (h.mul h).add (constants s (c.real _))

lemma input_fixed [CharZero E] (c : Clock k D s) (v : Roots k s r a b) (l : Slot) :
    rigid D s (input k s r a l) := by
  rcases l with ⟨j,u⟩
  have z:=constants s c.law.one
  have t:=(ExitRate.time D s).add (constants s (c.real (a j)))
  have h:=fixed c v j
  have i : rigid D s (r j)⁻¹ := by simpa only [one_div] using z.div h (v.live j)
  have g : rigid D s (((r j)⁻¹)^3) := by
    rw [pow_succ,sq]
    exact (i.mul i).mul i
  fin_cases u
  · exact i
  · exact z.sub (t.div h (v.live j))
  · exact g
  · exact t.mul g

lemma run_fixed [CharZero E] (c : Clock k D s) (v : Roots k s r a b) (p : Expr) :
    rigid D s (run k s r a p) := by
  induction p using MvPolynomial.induction_on with
  | C t => rw [run_C];exact constants s (c.real _)
  | add p q u w => rw [map_add];exact u.add w
  | mul_X p i u => rw [map_mul,run_X];exact u.mul (input_fixed c v i)

end
end Three.ExitAlphabet
