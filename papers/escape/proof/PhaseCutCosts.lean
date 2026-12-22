import PhasePrimeFinal

/-! Two negative energy thresholds for the rotation of the base. -/
namespace Three.PhaseCut
noncomputable section
open PhasePrice PhaseSpectrum PhaseMinimum PhaseWindow
variable {a b c d J x y k h A R δ u v : ℝ}


def openSign (c d J h : ℝ) :=
  floorEnergy c J<h ∨ (c<d ∧ floorEnergy (d-c) J<h)

def sealed (c d J h : ℝ) :=
  h≤floorEnergy c J ∧ (d≤c ∨ h<floorEnergy (d-c) J)

def edge (c d J h : ℝ) :=
  h≤floorEnergy c J ∧ c<d ∧ h=floorEnergy (d-c) J

def opt (T J : ℝ) := T/(2*J)

def Leak (c d J h x y : ℝ) :=
  Fits c d J h x y ∧ level c d h x y<h ∧ J*x^2<h+c*x+d*y

lemma trichotomy (c d J h : ℝ) : openSign c d J h ∨ sealed c d J h ∨ edge c d J h := by
  by_cases p:floorEnergy c J<h
  · exact .inl (.inl p)
  rcases le_or_gt d c with a|a
  · exact .inr (.inl ⟨le_of_not_gt p,.inl a⟩)
  rcases lt_trichotomy h (floorEnergy (d-c) J) with g|g|g
  · exact .inr (.inl ⟨le_of_not_gt p,.inr g⟩)
  · exact .inr (.inr ⟨le_of_not_gt p,a,g⟩)
  exact .inl (.inr ⟨a,g⟩)

lemma opt_pos (p : 0<c) (q : 0<J) : 0<opt c J := div_pos p (by positivity)

lemma square (q : 0<J) (c x : ℝ) :
    J*x^2-c*x=floorEnergy c J + J*(x-opt c J)^2 := by
  unfold opt floorEnergy
  field_simp
  ring

lemma best (q : 0<J) (c : ℝ) : J*(opt c J)^2=floorEnergy c J+c*opt c J := by
  have r:=square q c (opt c J)
  rw [sub_self,zero_pow (by decide),mul_zero,add_zero] at r
  exact sub_eq_iff_eq_add.mp r

lemma lower (q : 0<J) (c x : ℝ) : floorEnergy c J≤J*x^2-c*x := by
  rw [square q]
  exact le_add_of_nonneg_right (by positivity)

lemma unique (q : 0<J) (p : J*x^2-c*x≤floorEnergy c J) : x=opt c J := by
  rw [square q] at p
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (le_antisymm (by linarith only [p]) (by positivity))).resolve_left q.ne'))

end
end Three.PhaseCut
