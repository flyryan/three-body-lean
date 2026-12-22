import LineShapeCommon

/-! A fixed signed ratio forces algebraic velocities at any fixed energy and angular vector -/
namespace Three.LineShape
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic Ruler Axial
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {ℓ : V ℝ}


def SingleShape (S : Set Snapshot) := ∃ t : ℝ, ∀ r∈S, y r.1.pair = t • x r.1.pair

lemma at_point (w : Ruler.At m h ℓ S φ) {t : ℝ}
    (b : ∀ r∈S, y r.1.pair = t • x r.1.pair) :
    y (φ ∘ position) = φ (sc t) • x (φ ∘ position) := by
  funext i
  change φ (position (.inr i)) = φ (sc t) * φ (position (.inl i))
  rw [←map_mul,←sub_eq_zero,←map_sub,w.vanishes]
  rintro _ ⟨r,a,rfl⟩
  have l (j) : observe (relative r) (position j) = r.1.pair j := congrFun (read_q (w.valid r a)) j
  rw [map_sub,map_mul,read_scalar (w.valid r a),l,l,sub_eq_zero]
  exact congrFun (b _ a) i

lemma fixed_rates [CharZero E] (w : Ruler.At m h ℓ S φ) (u : m.Persists S) {t : ℝ}
    (b : ∀ r∈S, y r.1.pair = t • x r.1.pair) :
    y (φ ∘ velocity) = φ (sc t) • x (φ ∘ velocity) := by
  obtain ⟨D,d,e⟩ := w.flow u
  have c : D (φ (sc t)) = 0 := by rw [e,m.dsc,map_zero]
  have l : D ∘ φ ∘ position = φ ∘ velocity := by
    funext i
    change D (φ (position i)) = _
    rw [e,position,m.Dq]
    rfl
  have r : D ∘ y (φ ∘ position) = y (φ ∘ velocity) := congrArg Ruler.y l
  rw [at_point w b,dif_const_smul d c,show D ∘ x (φ ∘ position) = x (φ ∘ velocity)
    from congrArg Ruler.x l] at r
  exact r.symm

theorem algebraic (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (b : SingleShape S) : algebraicRates S := by
  obtain ⟨t,i⟩ := b
  have j := (same_prime s).mp p
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' S) j
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,k⟩
  by_contra v
  obtain ⟨Z,d,f,y₀⟩ := Jacobi.vertical w.valid w.kernel v
  exact w.immobile (has_snapshot j) d f y₀ (at_point w i) (fixed_rates w u i)

end
end Three.LineShape
