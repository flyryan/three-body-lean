import ShearFull

/-! Every equation of the family in positions and lengths is forced by its ordinary Cartesian position equations. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot} {φ : Phase →+* E}


theorem linked (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (k : (cartEquations S).height=(positionEquations S).height+4)
    (v : ∀ r∈C, m.Valid r) :
    Reach.lifted S≤Reach.lifted C ↔ positionEquations S≤positionEquations C := by
  have a := Sphere.triangle_required s p u k
  refine ⟨?_,distance s p (Shear.all s p u a k) a v⟩
  intro w f j
  have z : RealPhase.pos f∈Reach.lifted S := by
    rw [Tilt.proj_eq (m:=m) (fun _ i => (s i).1)] at j
    exact j
  rw [Tilt.proj_eq v]
  exact w z

theorem stable (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (v : C ⊆ m.shell h ℓ) (l : m.Invariant (equationsOf C)) :
    C⊆S ↔ positionEquations S≤positionEquations C :=
  (Reach.stable s p c u (Or.inl k) v l).trans (linked s p u k (fun _ i => (v i).1))

theorem compare (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (v : C ⊆ m.shell h ℓ) (l : m.Persists C) :
    C⊆S ↔ positionEquations S≤positionEquations C :=
  stable s p c u k v (invariant_set (fun _ i => (v i).1) l)

theorem range (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4) (q : Triple) :
    q∈Place.positions S ↔ q.apart ∧ m.Centered q ∧ 0≤h+m.potential q ∧
      positionEquations S≤RingHom.ker (MvPolynomial.eval q.pair) := by
  rw [Reach.range s p c u (Sphere.active s p k)]
  refine and_congr_right (fun a => and_congr_right (fun z => and_congr_right (fun _ => ?_)))
  have b : m.Valid (q,m.body 0) := ⟨a,z,m.body_centered _⟩
  have i := linked (C:={(q,m.body 0)}) s p u k (by simpa using b)
  rw [Reach.comparison,Set.forall_mem_singleton] at i
  have e : (observe (relative (q,m.body 0))).comp Reach.baseMap=pick q.pair :=
    RingHom.ext (Reach.forget (q,m.body 0))
  rw [Reach.above,e] at i
  refine i.trans ?_
  have y : positionEquations {(q,m.body 0)}=RingHom.ker (MvPolynomial.eval q.pair) := by
    ext f
    change (∀ r∈({(q,m.body 0)}:Set Snapshot), MvPolynomial.eval r.1.pair f=0) ↔ _
    rw [Set.forall_mem_singleton]
    rfl
  rw [y]

end
end Three.Shear
