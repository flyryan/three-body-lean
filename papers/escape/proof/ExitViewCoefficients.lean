import ExitViewSelect

/-! Extract the even coefficients first and then the isolated odd one. -/
namespace Three.ExitView
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {p : ListData} {L M N : Observe} {u e f : Edge}


lemma eliminate (A B C a b c d e : ℝ) (ha : a≠0) (hc : c≠0) (he : e≠0)
    (q : ∀ g h : ℝ,g^2=1 → h^2=1 →
      A*(g*a+h*b)+B*(-(1-g)*(h*c))+C*(-(1-h)*(g*d+h*e))=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  have v:=q 1 1 (by norm_num) (by norm_num)
  have w:=q (-1) 1 (by norm_num) (by norm_num)
  have x:=q 1 (-1) (by norm_num) (by norm_num)
  have y:=q (-1) (-1) (by norm_num) (by norm_num)
  have z : C=0 := (mul_eq_zero.mp (show C*e=0 by
    linear_combination v/4+w/4+x/4+y/4)).resolve_right he
  subst C
  have l : A=0 := (mul_eq_zero.mp (show A*a=0 by
    linear_combination v/2+x/2)).resolve_right ha
  subst A
  have m : B=0 := (mul_eq_zero.mp (show B*c=0 by
    linear_combination -w/2)).resolve_right hc
  exact ⟨rfl,m,rfl⟩

lemma sample (a : Edge → ℝ) (r : l≠e) (t : l≠f) (y : e≠f) (g h : ℝ) :
    tri (fun j=>masks l g h j*a j)=g*a l+h*(a e+a f) := by
  rw [tri_order _ r t y]
  simp [masks,r.symm,t.symm,mul_add,add_assoc]

end
end Three.ExitView
