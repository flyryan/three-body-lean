import RadialFieldFinal

/-! The quadratic equality need only hold eventually. -/
namespace Three.RadialRay
noncomputable section
open Filter Topology ExitPulse ExitGerm RadialForm
variable {f r : ℝ → ℝ} {p : Expr} {α γ H A B C : ℝ}

def expression (α γ A B C : ℝ) (r : ℝ → ℝ) (p : Expr) (s : ℝ) : ℝ :=
  body (RingHom.id ℝ) (s+α) (s+γ) (r s) A B C p

lemma square (q : ∀ᶠ s in atTop,r s ^ 2=(s+α)^2+H) :
    put r ^ 2=normSq time (k α) (k H) := by
  simp only [normSq,sq]
  apply equals (f:=fun s=>r s*r s) (g:=fun s=>(s+α)*(s+α)+H)
  simpa only [sq] using q

lemma evaluate (α γ A B C : ℝ) (r : ℝ → ℝ) (p : Expr) :
    body k (time+k α) (time+k γ) (put r) (k A) (k B) (k C) p =
      put (expression α γ A B C r p) := by
  exact RadialForm.germ (fun s=>s+α) r (fun s=>s+γ) A B C p
end
end Three.RadialRay
