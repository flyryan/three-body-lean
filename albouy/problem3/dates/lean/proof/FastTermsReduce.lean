import FastTermsSum

/-! Clearing a single common power for both functions without changing the finite time span. -/
namespace Three.FastTerms
noncomputable section
open Filter Topology Set PoleClock FastTurn PoleChart RealPhase RealPhase.Data FastSlide FastFlow FastRow
variable {m : Data} {S : Set Snapshot} {c d : ℝ} {J : Set ℝ} {M N : Span}
variable {F G P Q : Signal} {v u : ℝ → ℝ} {g : Phase}


def Agrees (B : Window m S) (n : ℕ) (f : Space → ℝ → ℝ) (F : Signal) :=
  ∀ w, B.legal w → ∀ t, f w t = w.1^n * F (B.read w) t

lemma raise {B : Window m S} {n : ℕ} {f : Space → ℝ → ℝ}
    (a : Row B.A.O M f) (b : Agrees B n f F) (k : ℕ) :
    ∃ g, Row B.A.O M g ∧ Agrees B (n+k) g F := by
  refine ⟨_,a.scale (Ready.par.pow k),?_⟩
  intro w j t
  simp only [pow_add,b w j t]
  ring

theorem SumOf.reduce (a : SumOf m c J M F P) (B : Window m S) :
    ∃ n f, Row B.A.O M f ∧ Agrees B n f F := by
  induction a with
  | @atom g v _ h _ =>
    obtain ⟨n,f,i,j⟩ := B.power g
    exact ⟨n,_,.pure i h,by
      intro w k t
      simp only [term,j w k,mul_assoc]⟩
  | plus _ _ i j =>
    obtain ⟨n,f,a,h⟩ := i
    obtain ⟨r,g,b,k⟩ := j
    obtain ⟨_,u,x⟩ := raise a h r
    obtain ⟨_,v,y⟩ := raise b k n
    rw [Nat.add_comm r] at y
    exact ⟨n+r,_,.add u v,fun w l t => by simp only [Pi.add_apply,x w l t,y w l t,mul_add]⟩

theorem together (a : SumOf m c J M F P) (b : SumOf m c J M G Q) (B : Window m S) :
    ∃ n f g, Row B.A.O M f ∧ Row B.A.O M g ∧ Agrees B n f F ∧ Agrees B n g G := by
  obtain ⟨n,f,i,h⟩ := a.reduce B
  obtain ⟨r,g,j,k⟩ := b.reduce B
  obtain ⟨f',u,x⟩ := raise i h r
  obtain ⟨g',v,y⟩ := raise j k n
  rw [Nat.add_comm r] at y
  exact ⟨n+r,f',g',u,v,x,y⟩

end
end Three.FastTerms
