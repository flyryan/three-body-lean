import OpenFieldFinal

/-! Only two real radii must satisfy positive-height equations on the ray. -/
namespace Three.OpenTail
noncomputable section
open Filter Topology ExitPulse ExitLift ExitAlphabet ExitGerm OpenMasks
variable {r : ℝ → Edge → ℝ} {a b : Edge → ℝ} {p : Expr} {f : ℝ → ℝ}


def pair (a b : Edge → ℝ) (r : ℝ → Edge → ℝ) : Prop :=
  ∀ e : Edge, e ≠ .z → 0 < b e ∧ ∀ᶠ s in atTop, r s e ^ 2 = normSq s (a e) (b e)

lemma fields (q : pair a b r) :
    Roots k time (dup (ExitRead.image r)) (dup a) (dup b) := by
  apply OpenMasks.double
  intro e h
  obtain ⟨d,u⟩:=q e h
  refine ⟨nz (f:=fun s=>r s e) ?_,?_,d⟩
  · filter_upwards [u] with s c
    intro n
    rw [n,normSq] at c
    nlinarith [sq_nonneg (s+a e)]
  simp only [normSq,sq]
  apply equals (f:=fun s=>r s e * r s e)
    (g:=fun s=>(s+a e)*(s+a e)+b e)
  simpa only [normSq,sq] using u

def read (r : ℝ → Edge → ℝ) (a : Edge → ℝ) (s : ℝ) :=
  liftR (RingHom.id ℝ) s (r s) a

lemma restore (a : Edge → ℝ) (r : ℝ → Edge → ℝ) :
    liftR k time (dup (ExitRead.image r)) a = ExitRead.image (read r a) := by
  funext e
  cases e <;> rfl

end
end Three.OpenTail
