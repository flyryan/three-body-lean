import AxialNormal

/-! At any ordinary member, moving the altitude in the base direction detects the equal-side equation to first order. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}


open MvPolynomial
lemma base_ne (v : m.Valid r) (t) : B t r.1.pair≠0 := by
  rw [B,edge]
  intro n
  have a := r.1.admissible.mpr v.1 t
  rw [RealPhase.dist,n,zero_dot,Real.sqrt_zero] at a
  exact a rfl

lemma transverse (v : m.Valid r) (i : r∈S) (t) :
    ∃ D, Law D ∧ D (normal t)∉positionEquations S := by
  let x := r.1.pair
  let y := arrange t 0 (B t x)
  let D := derivVec (C ∘ y)
  have d : Law D := deriv_law _
  refine ⟨D,d,fun a => ?_⟩
  have w : (eval x ∘ D) (normal t)=0 := a _ i
  have e : (eval x ∘ D) ∘ (X : Idx → R)=y := by
    funext j
    change eval x (derivVec (C ∘ y) (X j))=_
    rw [derivVec_X,Function.comp_apply,eval_C]
  have u : Rule (eval x) (eval x ∘ D) := d.post (eval x)
  rw [shift_normal u,e,show B t y=0 from (base_alt t 0 _).1,
    show H t y=B t x from (base_alt t 0 _).2,zero_dot,zero_add] at w
  exact (norm_positive (base_ne v t)).ne' w

lemma normal_value (a : Match m t S) : normal t∈positionEquations S :=
  fun r i => by rw [read_normal];exact bisector (a.dist _ i)

lemma normal_time (s : S ⊆ m.shell h 0) (a : Match m t S) :
    m.derivative (embedQ (normal t))∈equationsOf S := by
  rintro _ ⟨r,i,rfl⟩
  let T := observe (relative r) ∘ m.derivative ∘ embedQ
  have v := (s i).1
  have u : Rule (eval r.1.pair) T := by
    have e : (observe (relative r)).comp embedQ=eval r.1.pair :=
      RingHom.ext (applyQ v)
    rw [←e]
    exact (m.law.post (observe (relative r))).pre _
  have z : T ∘ (X : Idx → R)=r.2.pair := by
    funext j
    change observe (relative r) (m.derivative (C (Q j)))=_
    rw [m.Dq]
    exact congrFun (read_v v) j
  change T (normal t)=0
  rw [shift_normal u,z]
  exact change (a.rate r i)

end
end Three.Axial
