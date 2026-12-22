import ReachOrder

/-! Keep actual distances to recover the positions of both one-parameter families. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {u : Triple} {e : V ℝ} {σ : Edge → ℝ} {J : V ℝ → Prop}


lemma straight (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (a : Ruler.Straight S) (n : ¬algebraicRates S)
    (v : r∈m.shell h 0) (b : above S r) : r.1∈Place.positions S := by
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h 0 S (germAt U) := ⟨s,k⟩
  obtain ⟨σ,_,d⟩ := Collinear.signs w a
  obtain ⟨t,z,_⟩ := Stretch.available s p u (Or.inl a)
  have f := a.fixed s (first_order (fun _ j => (s j).1) u)
  have e : Collinear.Lines m h S σ (Collinear.ray S) :=
    fun _ => ⟨Collinear.member s f w d,Collinear.arrive w z d u n c⟩
  obtain ⟨_,i⟩ := landing w b v.1
  obtain ⟨y,l⟩ := (e.project _).mpr ⟨v.1.1,v.1.2.1,Place.room v.2.1,
    Reach.order v.1 i d,Reach.ray w v.1 i⟩
  exact ⟨(r.1,y),l,rfl⟩

lemma mirror (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (a : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+5)
    (v : r∈m.shell h 0) (b : above S r) : r.1∈Place.positions S := by
  obtain ⟨t,e,_,g,_⟩ := Place.reconstruct s p c a u k
  obtain ⟨U,j,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h 0 S (germAt U) := ⟨s,j⟩
  obtain ⟨L,i⟩ := landing w b v.1
  refine (g _).mpr ⟨v.1.1,v.1.2.1,Place.room v.2.1,?_,?_⟩
  · exact sub_eq_zero.mp (L.vanish (L.sub (i.lengths _) (i.lengths _))
      (sub_eq_zero.mpr (Place.twins w e)))
  exact Place.equivalent w (i.bearing v.1 rfl t) (L.axis i.coords t true)

end
end Three.Reach
