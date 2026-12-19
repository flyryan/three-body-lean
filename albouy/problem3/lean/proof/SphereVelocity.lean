import SphereLift

/-! Every represented triangle carries the full real velocity quadric at the given energy and angular momentum. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {u : Triple}


lemma sameK (l : (q,u)∈m.shell h ℓ) (a : (q,v)∈m.shell h ℓ) :
    weight m (RingHom.id ℝ) v.pair v.pair=weight m (RingHom.id ℝ) u.pair u.pair := by
  have k : m.kinetic v-m.potential q=m.kinetic u-m.potential q := a.2.1.trans l.2.1.symm
  rw [ordinary m a.1.2.2,ordinary m l.1.2.2,sub_left_inj.mp k]

theorem substitute (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (a : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+4) (l : (q,u)∈S)
    (b : (q,v)∈m.shell h ℓ)
    (f : Fits m q.pair (v.pair-u.pair) ∨ ℓ=0 ∧ Fits m q.pair v.pair) :
    (q,v)∈S := by
  obtain ⟨U,i,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have d : Ruler.At m h ℓ S (germAt U) := ⟨s,i⟩
  obtain ⟨κ,hq,hv⟩ := pointLink d l
  obtain ⟨W,j,e⟩ := Sphere.lift (v:=v) d hq hv f
  exact newPoint d c (Sphere.active s p k) (tight d a k) b.1 b.2.1 hq hv e j (sameK (s l) b)

theorem all_at_triangle (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S)
    (k : (cartEquations S).height=(positionEquations S).height+4) (l : (q,u)∈S)
    (n : area (q,u)≠0) (b : (q,v)∈m.shell h ℓ) : (q,v)∈S := by
  refine substitute s p c ⟨_,l,n⟩ k l b (Or.inl (triangle b.1.2.1 b.1.1 n ?_))
  rw [spinSub,sub_eq_zero]
  exact (levelSpin b).trans (levelSpin (s l)).symm

end
end Three.Sphere
