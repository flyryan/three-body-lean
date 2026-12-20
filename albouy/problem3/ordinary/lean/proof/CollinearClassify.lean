import CollinearMiddle

/-! Exactly the straight families with one free velocity parameter at fixed energy and angular momentum. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {σ : Edge → ℝ} {J : V ℝ → Prop} {U : V ℝ}


def Description (m : Data) (h : ℝ) (S : Set Snapshot) :=
  ∃ σ, Signed σ ∧ ∃ (n : ℕ) (f : Fin n → R), Lines m h S σ (fun u => Place.tests f u 0)

theorem Lines.sufficient (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (d : Lines m h S σ J) :
    m.Persists S ∧ Ruler.Straight S ∧
      (cartEquations S).height=(positionEquations S).height+5 := by
  have n := d.free s p
  exact ⟨d.fixed.sufficient s p c n (d.tangent s),fun _ i => (d.fixed _ i).1,
    (free_iff s p d.fixed).mpr n⟩

theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) :
    (m.Persists S ∧ Ruler.Straight S ∧
      (cartEquations S).height=(positionEquations S).height+5) ↔
      ℓ=0 ∧ Description m h S := by
  constructor
  · rintro ⟨u,a,k⟩
    obtain ⟨i,y⟩ := (middle_case s p k).1
    have n : ¬algebraicRates S := fun e => y (e i)
    obtain rfl := Ruler.straight_zero s p u a n
    obtain ⟨σ,z,d⟩ := Collinear.canonical s p c u a n
    obtain ⟨j,f,o⟩ := polynomial S
    exact ⟨rfl,σ,z,j,f,o ▸ d⟩
  rintro ⟨rfl,σ,_,_,_,d⟩
  exact d.sufficient s p c

theorem reconstruct (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (a : Ruler.Straight S)
    (u : m.Persists S) (k : (cartEquations S).height=(positionEquations S).height+5) :
    ∃ σ, Signed σ ∧ Lines m h S σ (ray S) ∧
      (∀ q, q∈positions S ↔ Position m h σ (ray S) q) ∧
      ∃ (n : ℕ) (f : Fin n → R), ray S=fun u => Place.tests f u 0 := by
  obtain ⟨i,y⟩ := (middle_case s p k).1
  obtain ⟨σ,g,d⟩ := Collinear.canonical s p c u a (fun e => y (e i))
  refine ⟨σ,g,d,?_,polynomial S⟩
  intro q
  rw [←d.project q]
  constructor
  · rintro ⟨⟨g,v⟩,l,rfl⟩
    exact ⟨v,l⟩
  rintro ⟨v,l⟩
  exact ⟨(q,v),l,rfl⟩

end
end Three.Collinear
