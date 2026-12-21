module

public import LineVary.Obstruction

@[expose] public section
namespace LineVary
noncomputable section
open LineRadial PowerSeries Finset
variable {A K : Type} [Field A] [Field K]
variable {I : Type} [Fintype I] {p : LineScale.Params A} {d : Table I A}
  {y : Flight I (Biv A)}

/-- On the zero-width slice the *whole* family of divided rows is determined
by a common scalar series, including at nonphysical values of the height. -/
theorem Model.slice [CharZero K] (a : Model d y) (i : I) (h : Data p d)
    (g : Polynomial A →+* K) :
    ∃ s, LineScale.Law (rebase (g.comp Polynomial.C) (g Polynomial.X) p) s ∧
      ∀ n, g ((test y n).coeff 0) = s.vol n := by
  let j:=probe g
  let P:=rebase (g.comp Polynomial.C) (g Polynomial.X) p
  have m : Data P (push j.atV (push pin d)) := by
    rw [show j=probe g from rfl,table]
    exact transfer _ _ h
  have c:=value (probe g) a
  have l:=linear (constant g d) (read_width g) (vary_width g) (fixed_height g) a
  rw [read_width,read_height] at c
  rw [read_height] at l
  have b : Base (push j.atV (push pin d)) (move j.up y) 0 P.w:=c
  have t : Tangent (push j.atV (push pin d)) (move j.up y) (move j.diff y) P.w:=l
  refine ⟨_,law m b t i,?_⟩
  intro n
  rw [test,Polynomial.coeff_divX,←derivative,determinant,←Pair.diff_coeff,diff_volume]
  exact (b.axis m i).vol _ _ _

def still {R : Type} [CommRing R] (f : R →+* K) : Pair R K := ⟨f,0,by simp⟩

lemma map_base {R : Type} [CommRing R] {d : Table I R} {x : Flight I R} {r w : R} (f : R →+* K) (h : Base d x r w) :
    Base (push f d) (move (PowerSeries.map f) x) (f r) (f w) :=
  value (still f) h

def evaluate (r w : A) : Biv A →+* A :=
  (Polynomial.evalRingHom w).comp (Polynomial.evalRingHom (Polynomial.C r))

omit [Fintype I] in
lemma map_pin (r w : A) : push (evaluate r w) (push pin d) = d := by
  simp [evaluate,pin,push]

lemma map_width (r w : A) : evaluate r w (width A) = r := by
  simp [evaluate,width]

lemma map_height (r w : A) : evaluate r w (height A) = w := by
  simp [evaluate,height]

theorem Model.realize (a : Model d y) (r w : A) :
    Base d (move (PowerSeries.map (evaluate r w)) y) r w := by
  have e:=map_base (evaluate r w) a
  rw [map_pin,map_width,map_height] at e
  exact e

#print axioms Model.slice
#print axioms Model.realize

end

end LineVary
