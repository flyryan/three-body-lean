import StretchLine

/-! Two geometric descriptions replace the criterion involving first derivatives. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


def Mirror (m : Data) (S : Set Snapshot) :=
  (∃ r∈S, area r≠0) ∧ ∃ t, Match m t S ∧ Scales t S

lemma axes (b : ∃ r∈S, area r≠0) (s : S ⊆ m.shell h 0) (a : Match m t S) :
    Axes t S := by
  obtain ⟨r,i,n⟩ := b
  exact ⟨⟨r,i,both n t⟩,fun _ j => a.axes s j⟩

lemma Mirror.tangent (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (v : Mirror m S) : tangent S := by
  obtain ⟨b,t,a,g⟩ := v
  exact g.everywhere s p (axes b s a)

lemma Mirror.isosceles (v : Mirror m S) : m.isosceles S := by
  obtain ⟨_,t,a,_⟩ := v
  exact Axial.choose.mpr ⟨t,a⟩

theorem geometric (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ¬algebraicRates S) (g : Ruler.Straight S ∨ m.isosceles S) :
    Linear S ∨ Mirror m S := by
  by_cases a : Ruler.Straight S
  · exact Or.inl (linear s p u a n)
  have b : ∃ r∈S, area r≠0 := by by_contra! z;exact a z
  obtain ⟨t,v⟩ := Axial.choose.mp (g.resolve_left a)
  exact Or.inr ⟨b,t,v,(axes b s v).scales s p u n⟩

theorem sufficient (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (n : ¬algebraicRates S)
    (g : Linear S ∨ Mirror m S) : m.Persists S := by
  rcases g with z|v
  · exact z.1.sufficient s p c n z.tangent
  exact Axial.converse s p c v.1 n v.isosceles (v.tangent s p)

end
end Three.Stretch
