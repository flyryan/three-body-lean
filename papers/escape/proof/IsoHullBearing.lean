import IsoStartFinal

/-! The normalized directed base is a time constant even at a midpoint. -/
namespace Three.IsoHull
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineLaunch IsoSample IsoDegrees Stretch
variable {m : Data} {h : ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {w : Bool → V ℝ}


lemma measured (k : m.Valid r) (t) (j : Fin 3) :
    observe (relative r) (Place.frame t 0 (.inl j))=Place.bearing t r.1.pair j := by
  rw [←Place.shot k]
  exact congrFun (Place.readFrame (observe (relative r)) t 0) (.inl j)

theorem directed (k : r∈m.shell h 0) (a : Match m t (hull m r))
    (i : b∈hull m r) : Place.bearing t b.1.pair=Place.bearing t r.1.pair := by
  obtain ⟨U,k₁,_⟩:=Jacobi.generic (W:=relative '' (hull m r)) ((same_prime (level k)).mp (cart_prime k))
  have q : Ruler.At m h 0 (hull m r) (germAt U):=⟨level k,k₁⟩
  obtain ⟨F,o⟩:=Jacobi.time q.level (persistent m r) q.kernel
  have y := Place.radius (germAt U) t
  have z := Place.base2 (germAt U) t
  obtain ⟨d,c⟩:=Symmetry.Gram.Coordinates.proportional (IsoSample.parallel q a false)
    (z.symm.trans_ne (mul_ne_zero y y))
  have j : F ∘ B t (germAt U ∘ position)=d • B t (germAt U ∘ position) :=
    (IsoSample.step o t false).trans c
  have e:=Place.still o.law y (Place.lengthRate o.law y z j) j
  funext l
  rw [←measured i.1,←measured k.1]
  apply LineOrbit.constant k.1 i
  rw [←Trace.equations k.1,←q.vanishes,←o.flow]
  have f : germAt U (Place.frame t 0 (.inl l))=Place.unit (germAt U) t l :=
    congrFun (Place.readFrame (germAt U) t 0) (.inl l)
  rw [f]
  exact congrFun e l

end
end Three.IsoHull
