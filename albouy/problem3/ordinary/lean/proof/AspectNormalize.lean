import AspectScale

/-! Unit third side and cleared inverse cubes. The zero or negative specializations later on are algebraic tests. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E} {r f : Edge → E}


def coeff (u v : E) : Edge → E
  | .x => v^3
  | .y => u^3
  | .z => u^3*v^3

def Model (Q : Idx → E) (u v : E) :=
  Rigidity.square Q .x=u^2 ∧ Rigidity.square Q .y=v^2 ∧ Rigidity.square Q .z=1

lemma normalize (p : Rigidity.Newton m g Q r f) :
    Model ((r .z)⁻¹ • Q) (r .x/r .z) (r .y/r .z) ∧
    ∃ b : E, coeff (r .x/r .z) (r .y/r .z)=b • f := by
  have c (i : Edge) : Rigidity.square ((r .z)⁻¹ • Q) i=(r i/r .z)^2 := by
    have k : B i ((r .z)⁻¹ • Q)=(r .z)⁻¹ • B i Q := Axial.scale _ i false _
    rw [Rigidity.square,k,mul_dot,dot_mul,←Rigidity.square,p.length,div_eq_mul_inv]
    ring
  have z := (p.positive .z).ne'
  refine ⟨⟨c _,c _,by rw [c,div_self z,one_pow]⟩,
    (r .x/r .z)^3*(r .y/r .z)^3*(r .z)^3/(g m.G),?_⟩
  funext i
  change _=_*f i
  apply mul_right_cancel₀ (pow_ne_zero 3 (p.positive i).ne')
  have h := (map_ne_zero_iff g g.injective).mpr m.hG.ne'
  rw [mul_assoc _ (f i),p.inverse,div_mul_cancel₀ _ h]
  cases i <;> simp only [coeff,div_pow] <;> field_simp

end
end Three.Aspect
