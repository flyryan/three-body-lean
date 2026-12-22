import ShapeForceOrders

/-! Force asymptotics alone suffice for all the first-order conditions of the angular calculation. -/
namespace Three.ShapeForce
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}


lemma Core.limit (p : Parameters H k u v L) (g : Clock H s) (m : u+v≠0)
    (t : s^2+2*L*c=1+L^2) (v₁ : H (eta L s)=2*eta L s)
    (r : Core g u v L a b e d) :
    Start g (eta L s) c (SpaceGravity.scaled s (u+v) (b+e))
      (SpaceGravity.scaled s (u+v) (b-e)) (SpaceGravity.scaled s (u+v) (a+d)) (SpaceGravity.scaled s (u+v) (a-d))
      (skew L) (center L) (lead u v L/(u+v)) ((v*L-u/L)/(u+v)) := by
  have o : Step g (eta L s) :=
    ⟨.basic (p.angle g t).2,div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ g.nz)) p.nz,v₁⟩
  have f:H (u+v)=0:=by rw [g.law.add,p.first,p.second,zero_add]
  have i:=(r.up.add r.down).toLead m p.nz f p.ratio
  have j:=(r.up.sub r.down).toLead m p.nz f p.ratio
  have h:=((r.left.add r.right).toLead m p.nz f p.ratio).read o
  have n:=(r.left.sub r.right).toLead m p.nz f p.ratio
  obtain ⟨d₀,y,t₀,k₀⟩:=SpaceGravity.shape g p t
  have z : Lead g (eta L s) c (center L) (1/2):=⟨d₀,y,.basic t₀,k₀⟩
  refine ⟨o,z,i,j,?_,?_,SpaceGravity.balance p.nz m,center_square p.nz,
    div_ne_zero p.positive m,p.gap⟩
  · rwa [show (-v+ -u)/(u+v) = -1 from (div_eq_iff m).mpr (by ring)] at h
  apply (n.add (j.mul z o)).congr rfl
  · have l:=offset_formula (u:=u) (v:=v) p.nz
    rw [div_mul_eq_mul_div,←add_div,←mul_div_assoc,skew,←offset,←l]
  ring

end
end Three.ShapeForce
