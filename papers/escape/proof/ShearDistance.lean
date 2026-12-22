import ShearSurvival

/-! The ordinary Cartesian position ideal controls every equation involving positive lengths and reciprocals. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot} {φ : Phase →+* E}


lemma extension [CharZero E] [IsAlgClosed E] (w : Ruler.At m h ℓ S φ)
    (a : Restriction.All (positionEquations S)) (b : ∃ r∈S, area r≠0)
    (v : m.Valid r) (j : ∀ f∈positionEquations S, MvPolynomial.eval r.1.pair f=0) :
    Reach.above S r := by
  obtain ⟨B,d,k,h⟩ := coordinates w a b
  have e : RingHom.ker ((φ.comp Reach.baseMap).comp RealPhase.pos) ≤
      RingHom.ker (((observe (relative r)).comp Reach.baseMap).comp RealPhase.pos) := by
    intro f l
    change observe (relative r) (embedQ f)=0
    rw [applyQ v]
    apply j
    rw [Tilt.proj_eq w.valid,←w.kernel]
    exact l
  have z := survive (φ:=φ.comp Reach.baseMap) d k h e
  intro g i
  apply z
  change Reach.baseMap g∈equationsOf S at i
  rw [←w.kernel] at i
  exact i

lemma extend (w : Ruler.At m h ℓ S φ) :
    Ruler.At m h ℓ S ((algebraMap E (AlgebraicClosure E)).comp φ) := by
  refine ⟨w.level,?_⟩
  rw [←w.kernel]
  ext p
  rw [RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply,
    map_eq_zero_iff _ (algebraMap E (AlgebraicClosure E)).injective]

theorem distance (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : Restriction.All (positionEquations S)) (b : ∃ r∈S, area r≠0)
    (v : ∀ r∈C, m.Valid r) (j : positionEquations S≤positionEquations C) :
    Reach.lifted S≤Reach.lifted C := by
  obtain ⟨U,i,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,i⟩
  rw [Reach.comparison]
  exact fun r z => extension (extend w) a b (v r z) (fun _ g => j g r z)

end
end Three.Shear
