import StretchDerivative

/-! Regular members give tangency by independent rescaling. Primality carries the resulting polynomial identity through zero altitudes. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open MvPolynomial

lemma Scales.at_regular (a : Axes t S) (b : Scales t S)
    (l : r∈S) (k : ∀ i, Axial.axis t i r.1.pair≠0) {p : R}
    (v : p∈positionEquations S) : Axial.linear p r=0 := by
  have f (j) := Symmetry.Gram.Coordinates.proportional (a.held r l j) (norm_positive (k j)).ne'
  obtain ⟨c,u⟩ := f false
  obtain ⟨d,w⟩ := f true
  apply contact
  intro x
  have g (j) (y : ℝ) (z : Axial.axis t j r.2.pair=y • Axial.axis t j r.1.pair) :
      Axial.axis t j (r.1.pair+x • r.2.pair)=(1+x*y) • Axial.axis t j r.1.pair := by
    rw [Axial.add,Axial.scale,z,smul_smul,add_smul,one_smul]
  have h := base_alt t ((1+x*c) • B t r.1.pair) ((1+x*d) • Axial.H t r.1.pair)
  have e : r.1.pair+x • r.2.pair=resize t r.1.pair (1+x*c) (1+x*d) :=
    unique (t:=t) ((g false _ u).trans h.1.symm) ((g true _ w).trans h.2.symm)
  rw [e]
  exact b _ v _ l _ _

lemma Scales.everywhere (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : Axes t S) (b : Scales t S) : tangent S := by
  obtain ⟨r,l,k⟩ := a.witness
  obtain ⟨i,n⟩ := exists_coord (k true)
  let c := Axial.axis t true position i
  have y (q) (f : m.Valid q) : observe (relative q) c=Axial.axis t true q.1.pair i := by
    have u := hom (observe (relative q)) t true position
    rw [read_q f] at u
    exact congrFun u i
  have nz : c∉equationsOf S := by
    intro e
    apply n
    rw [←y r (s l).1]
    exact e _ (Set.mem_image_of_mem relative l)
  have v : ∀ r∈S, m.Valid r := fun _ l => (s l).1
  apply (tangent_iff v).mpr
  intro f w
  have u : f∈positionEquations S := by rw [Tilt.proj_eq v];exact w
  refine (((same_prime s).mp p).mem_or_mem ?_).resolve_left nz
  rintro _ ⟨q,j,rfl⟩
  rw [map_mul,y q (v q j),read_linear (v q j)]
  by_cases m' : Axial.axis t true q.1.pair=0
  · rw [m',Pi.zero_apply,zero_mul]
  have h : ∀ g, Axial.axis t g q.1.pair≠0 := by
    rintro (_|_)
    · exact base_ne (v _ j) t
    exact m'
  rw [b.at_regular a j h u,mul_zero]

end
end Three.Stretch
