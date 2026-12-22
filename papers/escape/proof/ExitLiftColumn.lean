import ExitLiftRead

/-! A weighted sum in the three distance coordinates has the expected numerators. -/
namespace Three.ExitLift
noncomputable section
open RealPhase ZPlane LogPole LinePole ExitPulse ExitForce ExitRate ExitPlane 
variable {E : Type} [Field E] [CharZero E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {r P Q : Edge → E} {a b c u w : Edge → ℝ} {F G : Edge → Edge → ℝ}


def mix (c : Edge→ℝ) (F : Edge→Edge→ℝ) (i : Edge) := weigh c (fun j=>F j i)
def read (k : ℝ →+* E) (c : Edge→ℝ) (P : Edge→E) := weigh (k ∘ c) P

omit [CharZero E] in
lemma column (s : E) (r : Edge→E) (F G : Edge→Edge→ℝ) (c : Edge→ℝ) :
    read k c (fun j=>terms k s r (F j) (G j)) =
      terms k s r (mix c F) (mix c G) := by
  simp only [read,weigh,Function.comp_apply,terms,mix,map_add,map_mul,term,div_eq_mul_inv]
  ring

omit [CharZero E] in
lemma derivative (h : Clock k D s) (P : Edge→E) (c : Edge→ℝ) :
    D (read k c P) = read k c (D ∘ P) := by
  simp only [read,weigh,Function.comp_apply,h.law.add,prodD h.law,h.real,zero_mul,zero_add]

omit [CharZero E] in
lemma joined (h : Clock k D s) (f : projected k D s r P F G) (c : Edge→ℝ) :
    D (D (read k c P))=terms k s r (mix c F) (mix c G) := by
  rw [derivative h,derivative h,←column]
  exact congrArg (read k c) (funext f)

lemma weighted_rate (h : Clock k D s) (p : Roots k s r a b)
    (f : projected k D s r P F G) (c : Edge→ℝ) : rigid D s (D (read k c P)) :=
  fixed_rate h p (joined h f c)

end
end Three.ExitLift
