import ExitRankConic

/-! A derivation fixing the conic acts only on its displacement. -/
namespace Three.ExitRank
noncomputable section
open RealPhase ZPlane LogPole LinePole ExitPulse ExitForce ExitRate ExitPlane ExitLift
variable {E : Type} [Field E] [CharZero E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {r P Q : Edge → E} {a b c u w : Edge → ℝ} {F G : Edge → Edge → ℝ}


omit [CharZero E] in
lemma fixed (h : Clock k D s) (a b c : Edge→ℝ) (i : Edge) :
    rigid D s (curve k s a b c i) ∧ rigid D s (tangent k s a b i) := by
  have α:=time D s
  have r (x : ℝ) : rigid D s (k x):=constants s (h.real x)
  have l : rigid D s 2 := rigid.numeral D s 2
  exact ⟨((α.sq.mul (r _)).add (α.mul (r _))).add (r _), ((l.mul α).mul (r _)).add (r _)⟩

omit [CharZero E] in
lemma vary (h : Clock k D s) (a b c : Edge→ℝ) (P : Edge→E)
    (p : variation D s W) :
    W (vol (tangent k s a b) (curve k s a b c) P) =
    vol (tangent k s a b) (curve k s a b c) (W ∘ P) := by
  have f (i : Edge) :
      W (blade (tangent k s a b) (curve k s a b c) i)=0 := by
    have u (j) := (fixed h a b c j).1 W p
    have v (j) := (fixed h a b c j).2 W p
    cases i <;> simp only [blade,p.1.sub,prodD p.1,u,v,zero_mul,mul_zero,add_zero,sub_zero]
  simp only [vol,weigh,p.1.add,prodD p.1,f,zero_mul,zero_add,Function.comp_apply]

end
end Three.ExitRank
