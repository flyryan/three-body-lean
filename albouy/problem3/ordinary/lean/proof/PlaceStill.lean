import PlaceBase

/-! Normalized directions remain usable at a crossing. Both the altitude and its velocity may vanish. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {c : ℝ →+* E} {D F Z : E → E}
  {U V' X Y : V E} {r s a b : E}
  {k : Link c (RingHom.id ℝ)} {u v : ℝ} {W T : V ℝ}


def stationary (c : ℝ →+* E) (r s : E) (X P : V E) :=
  ∀ Z : E → E, Delta c Z → Z r=0 → Z s=0 → Z ∘ X=0 → Z ∘ P=0

lemma stationary_unit (n : r+s≠0) : stationary c r s X (normed X (r+s)) := by
  intro Z d i j l
  exact Place.still d.law n (a:=0) (by rw [d.law.add,i,j,zero_add,zero_mul])
    (l.trans (zero_smul _ _).symm)

lemma stationary_index (v : ℝ) (j) (n : X j≠0) :
    stationary c r s X (c v • normed X (X j)) := by
  intro Z d _ _ f
  have l := Place.still d.law n (a:=0)
    ((show Z (X j)=0 from congrFun f j).trans (zero_mul _).symm) (f.trans (zero_smul _ _).symm)
  funext u
  change Z (c v*normed X (X j) u)=0
  rw [prodD d.law,d.fixed,show Z (normed X (X j) u)=0 from congrFun l u,mul_zero,zero_mul,add_zero]

lemma pivotExists {X : V E} {T : V ℝ} (n : X≠0) (f : k.vec X T) :
    ∃ j, X j≠0 ∧ (T≠0 → T j≠0) := by
  by_cases h : T=0
  · obtain ⟨j,z⟩ := Function.ne_iff.mp n
    exact ⟨j,z,fun i => (i h).elim⟩
  obtain ⟨j,z⟩ := Function.ne_iff.mp h
  exact ⟨j,k.nz (f j) z,fun _ => z⟩

end
end Three.Place
