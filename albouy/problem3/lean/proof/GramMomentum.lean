import GramAxis

/-! A common turn of the four columns turns the two momenta and
their total angular vector about the same axis. -/
namespace Three.RealPhase.Data.Shape
noncomputable section
open Symmetry Symmetry.Gram

def coords : Coordinates Phase where
  c := sc
  C := columns
  x := Xcol
  y := Ycol
  hx := by simp [columns,Xcol]
  hy := by simp [columns,Ycol]
  determines := by
    intro _ _ _ _ d v z
    exact by_columns d v z

variable {m : Data} {P : Ideal Phase} {ℓ : V ℝ} {h : ℝ}
    {E : Type} [Field E] {φ : Phase →+* E} {Z : E → E} {a : V E}

lemma momenta (m : Data) (t : coords.Reading P φ Z)
    (u : ∀ y∈coords.C, Moves Z 0 a (φ ∘ y)) :
    Moves Z 0 a (φ ∘ m.P₁) ∧ Moves Z 0 a (φ ∘ m.P₂) := by
  have x := u (edgeV .x) (by simp [coords,columns])
  have y := u (edgeV .y) (by simp [coords,columns])
  have both (p q : ℝ) :
      Moves Z 0 a (φ ∘ (sc m.det⁻¹ • (sc p • edgeV .x + sc q • edgeV .y))) := by
    rw [smap,map_addv,smap,smap]
    exact ((x.scale t.law (t.base p)).add t.law
      (y.scale t.law (t.base q))).scale t.law (t.base _)
  exact ⟨both (m.m₂⁻¹+m.m₃⁻¹) m.m₂⁻¹,both m.m₂⁻¹ (m.m₁⁻¹+m.m₂⁻¹)⟩

lemma angle (m : Data) (t : coords.Reading P φ Z)
    (u : ∀ y∈coords.C, Moves Z 0 a (φ ∘ y)) : Moves Z 0 a (φ ∘ m.L) := by
  obtain ⟨p,q⟩ := momenta m t u
  have x := (u _ coords.hx).wedge t.law p
  have y := (u _ coords.hy).wedge t.law q
  rw [L,map_addv,map_cross,map_cross]
  rw [zero_add] at x y
  exact x.add t.law y

theorem direction (l : m.joint h ℓ ≤ P) : coords.Direction P ℓ := by
  intro E _ _ φ Z t a k
  have e : φ ∘ m.L=φ ∘ (coords.c ∘ ℓ) := by
    funext i
    have v := (t.ker _).mpr ((joint_le.mp l).2 i)
    rw [map_sub,sub_eq_zero] at v
    exact v
  have b := angle m t k
  rw [Moves,e,t.normal,turn,zero_smul,zero_add] at b
  exact b.symm

#print axioms direction
end
end Three.RealPhase.Data.Shape
