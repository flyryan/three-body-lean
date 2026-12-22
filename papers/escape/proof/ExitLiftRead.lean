import ExitLineFinal

/-! Normalized radii and three projections of an impulse. -/
namespace Three.ExitLift
noncomputable section
open RealPhase ZPlane LogPole LinePole ExitPulse ExitForce ExitRate ExitPlane 
variable {E : Type} [Field E] [CharZero E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {r P Q : Edge → E} {a b c u w : Edge → ℝ} {F G : Edge → Edge → ℝ}


structure Clock (k : ℝ →+* E) (D : E → E) (s : E) : Prop where
  law : Law D
  step : D s=1
  real : ∀ x,D (k x)=0

structure Roots (k : ℝ →+* E) (s : E) (r : Edge → E) (a b : Edge→ℝ) : Prop where
  live : ∀ i,r i ≠ 0
  square : ∀ i,r i^2=normSq s (k (a i)) (k (b i))
  height : ∀ i,0<b i

def terms (k : ℝ →+* E) (s : E) (r : Edge → E) (u w : Edge→ℝ) :=
  term s (r .x) (k (u .x)) (k (w .x)) + term s (r .y) (k (u .y)) (k (w .y)) +
  term s (r .z) (k (u .z)) (k (w .z))

def projected (k : ℝ →+* E) (D : E → E) (s : E) (r P : Edge→E) (F G : Edge→Edge→ℝ) :=
  ∀ j,D (D (P j)) = terms k s r (F j) (G j)

lemma fixed_rate (h : Clock k D s) (p : Roots k s r a b)
    (q : D (D x)=terms k s r u w) : rigid D s (D x) := by
  have j (i) : integrable D s (term s (r i) (k (u i)) (k (w i))) :=
    integrable.of_line h.law h.step (h.real _) (h.real _) (h.real _) (h.real _)
      (p.square i) (p.live i) ((map_ne_zero k).mpr (p.height i).ne')
  apply integrable.rate h.law
  rw [q]
  exact integrable.add h.law (integrable.add h.law (j .x) (j .y)) (j .z)

lemma projected.fixed (h : Clock k D s) (p : Roots k s r a b)
    (f : projected k D s r P F G) (i : Edge) : rigid D s (D (P i)) :=
  fixed_rate h p (f i)

end
end Three.ExitLift
