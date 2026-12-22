import IncidenceArea

/-! Specialize the rational parameters at each noncollinear point of the given family. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {K : Ideal Normals} {E : Type} [Field E] {c : ℝ →+* E} {N A B : V E}


open Place

lemma area_test (a : K ≤ ideal S) (k : r∈S) :
    K≤RingHom.ker (eval (area r)) := by
  intro f e
  have d : atArea f∈positionEquations S := a e
  have z := d r k
  rw [Triple.pair,eval_area] at z
  exact z

lemma Free.point (d : Free K c N A B) (a : K ≤ ideal S) (k : r∈S) (w : area r≠0) :
    factor N A B≠0 ∧ ∃ l : Link c (RingHom.id ℝ), l.vec (pair N A B) r.1.pair := by
  obtain ⟨u,v,j,e⟩ := section_at (x₀:=r.1.b-r.1.a) (y₀:=r.1.c-r.1.b) w
  obtain ⟨l,f,x,y⟩ := d.atPoint _ (area_test a k) u v
  have q : l.rel (factor N A B) (factor (area r) u v) :=
    l.neg (l.dot (Sphere.crossMap l x f) y)
  have p : factor (area r) u v≠0 := j.trans_ne one_ne_zero
  refine ⟨l.nz q p,l,?_⟩
  change l.vec (pair N A B) (pack (r.1.b-r.1.a) (r.1.c-r.1.b))
  rw [←e]
  rintro (i|i)
  · exact Sphere.crossMap l x f i
  exact l.scale (l.inverse q p) (Sphere.crossMap l y f) i

lemma Free.below (d : Free K c N A B) (a : K ≤ ideal S) (w : Case m h S) :
    RingHom.ker (project c N A B) ≤ positionEquations S := by
  intro f e
  rw [Tilt.proj_eq (m:=m) (fun _ i => (w.shell i).1)]
  change embedQ f∈equationsOf S
  apply SpanSpace.dense w.shell w.prime w.tri
  intro r k n
  obtain ⟨_,l,v⟩ := d.point a k n
  rw [applyQ (w.shell k).1]
  exact l.vanish (l.eval v f) e

end
end Three.Incidence
