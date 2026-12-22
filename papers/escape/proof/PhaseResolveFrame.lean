import PhasePathFinal

/-! Axial and transverse coordinates with signed lengths and fixed directions. -/
namespace Three.PhaseResolve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ}

def Basis (j : Bool) (ℓ e X Y : V ℝ) :=
  PhaseAltitude.Direction ℓ X ∧ Y ⋆₃ Y=1 ∧ ℓ ⋆₃ Y=0 ∧ (j=false → X=e)

def width (j : Bool) (A D : ℝ) := if j then A else D

def site (m : Data) (t : Edge) (j : Bool) (X Y : V ℝ) (A D : ℝ) :=
  m.body (width (!j) A D • Stretch.slide t j X+width j A D • Stretch.slide t (!j) Y)

def start (m : Data) (t : Edge) (j : Bool) (ℓ X Y : V ℝ) (A D α β : ℝ) : Snapshot :=
  (site m t j X Y A D,rate m t j ℓ (width j A D • Y) α β)

lemma fixed (m : Data) (t : Edge) (j : Bool) (X Y : V ℝ) (A D : ℝ) :
    axis t j (site m t j X Y A D).pair=width (!j) A D • X := by
  have k:j≠(!j):=by cases j <;> decide
  rw [site,body_pair,Axial.add,Axial.scale,Axial.scale,
    selfSlide,otherSlide k,smul_zero,add_zero]

lemma rotating (m : Data) (t : Edge) (j : Bool) (X Y : V ℝ) (A D : ℝ) :
    axis t (!j) (site m t j X Y A D).pair=width j A D • Y := by
  have k:(!j)≠j:=by cases j <;> decide
  rw [site,body_pair,Axial.add,Axial.scale,Axial.scale,
    selfSlide,otherSlide k,smul_zero,zero_add]

lemma rebuild (a : axis t j q=width (!j) A D • X) (b : axis t (!j) q=width j A D • Y)
    (m : Data) : q=(site m t j X Y A D).pair := by
  apply sub_eq_zero.mp
  apply Axial.determines t
  intro i
  rw [Axial.sub]
  by_cases k : i=j
  · rw [k,a,fixed,sub_self]
  have f:i=(!j):=by cases i <;> cases j <;> first | rfl | contradiction
  rw [f,b,rotating,sub_self]

lemma unit_sq (u : X ⋆₃ X=1) (A : ℝ) : (A • X) ⋆₃ (A • X)=A^2 := by
  rw [mul_dot,dot_mul,u,mul_one,pow_two]

end
end Three.PhaseResolve
