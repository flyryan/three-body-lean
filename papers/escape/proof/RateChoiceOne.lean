import RateWidthFinal

/-! Either finite coordinate values off a position equation or an interval at each generic state. -/
namespace Three.RateChoice
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateWidth
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


def generic (S : Set Snapshot) (i : Idx) :=
  ∃ g : CartesianRing,g∉cartEquations S ∧
    ∀ r∈S,eval (cartVars r) g≠0 → wide S i r

lemma has (p : (cartEquations S).IsPrime) : S.Nonempty := by
  by_contra c
  apply p.ne_top
  apply top_unique
  intro f _ r k
  exact (c ⟨r,k⟩).elim

theorem criterion (u : ∀ r∈S,m.Valid r) (a : m.algebraicOnEnergy h S)
    (p : (cartEquations S).IsPrime) (i : Idx) : generic S i ↔ ¬rateEquation S i := by
  constructor
  · rintro ⟨_,k,t⟩ e
    exact RateWidth.exclusive p e k t
  exact RateWidth.interval u a (has p)

theorem at_date {i : Idx} {r : Snapshot} (t : wide S i r) :
    ∃ l b : ℝ,l < r.2.pair i ∧ r.2.pair i < b ∧
      ∀ x∈Ioo l b,∃ v : Triple,(r.1,v)∈S ∧ v.pair i=x := by
  obtain ⟨l,b,g,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp t
  exact ⟨l,b,g.1,g.2,fun _ w=>h w⟩

end
end Three.RateChoice
