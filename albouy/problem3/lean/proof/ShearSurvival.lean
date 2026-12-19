import ShearFractions

/-! No new equation on the distance cover once the square classes are independent. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {L : Type} [Field L] {G H : Subring (E × L)} {r s t : E × L}
  {φ : domain →+* E} {ψ : domain →+* L}


lemma whole (f : domain →+* (E × L))
    (v : ∀ p, f (RealPhase.pos p)∈G) (a : f (ρ .x)∈G) (b : f (ρ .y)∈G)
    (c : f (ρ .z)∈G) (u : domain) : f u∈fractions G := by
  have h (t) : f (ρ t)∈G := by cases t <;>assumption
  apply induction_domain (B:=(fractions G).comap f)
  · exact fun p => over (v p)
  · exact fun t => over (h t)
  exact fun t => reciprocals f (h t)

theorem survive [CharZero E] (p : FieldInside B)
    (q : ∀ u, φ (RealPhase.pos u)∈B)
    (c : Seven B (φ (ρ .x)*φ (ρ .x)) (φ (ρ .y)*φ (ρ .y)) (φ (ρ .z)*φ (ρ .z)))
    (a : RingHom.ker (φ.comp RealPhase.pos)≤RingHom.ker (ψ.comp RealPhase.pos)) :
    RingHom.ker φ ≤ RingHom.ker ψ := by
  let m := φ.prod ψ
  let G := (m.comp RealPhase.pos).range
  have d : Graph B G := by
    constructor
    · rintro _ ⟨f,rfl⟩ j
      exact a j
    rintro _ ⟨f,rfl⟩
    exact q f
  have v (u) : m (RealPhase.pos u)∈G := ⟨u,rfl⟩
  have i (t) : m (ρ t)*m (ρ t)∈G := by rw [←map_mul,ρ_pair];exact v _
  obtain ⟨H,s,g,x,y,z⟩ := d.extend p (i .x) (i .y) (i .z) c
  exact fun u j => quotient s (m u) (whole m (fun f => g (v f)) x y z u) j

end
end Three.Shear
