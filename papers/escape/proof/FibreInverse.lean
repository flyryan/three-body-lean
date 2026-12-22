import FibreMetric

/-! The same invertible linear change for positions and speeds.
Identities are stated for vectors so both split components follow. -/
namespace Three.RealPhase.Fibre.Mix
noncomputable section
variable {E : Type} [Field E] (g : Mix E) {x y u v n : V E} {Z : E → E}

def L (x : V E) := g.a⁻¹ • x
def R (x y : V E) := g.b⁻¹ • (y-g.c • g.L x)

lemma left (x) : g.a • g.L x=x := smul_inv_smul₀ g.na x
lemma right (x y) : g.c • g.L x+g.b • g.R x y=y := by
  rw [R,smul_inv_smul₀ g.nb,add_comm,sub_add_cancel]

lemma undo (p : x=g.a • u) (q : y=g.c • u+g.b • v) :
    g.L x=u ∧ g.R x y=v := by
  have e : g.L x=u := by rw [p,L,inv_smul_smul₀ g.na]
  exact ⟨e,by rw [R,e,q,add_sub_cancel_left,inv_smul_smul₀ g.nb]⟩

lemma vanish : g.L x=0 ∧ g.R x y=0 ↔ x=0 ∧ y=0 := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by rw [←g.left x,a,smul_zero],
      by rw [←g.right x y,a,b,smul_zero,smul_zero,zero_add]⟩
  · rintro ⟨rfl,rfl⟩;simp [L,R]

lemma stays (a : n ⋆₃ x=0) (b : n ⋆₃ y=0) :
    n ⋆₃ g.L x=0 ∧ n ⋆₃ g.R x y=0 := by
  have e : n ⋆₃ g.L x=0 := by rw [L,dot_mul,a,mul_zero]
  exact ⟨e,by rw [R,dot_mul,dot_sub,dot_mul,e,b,mul_zero,sub_zero,mul_zero]⟩

variable {g}
lemma Fixed.differentiate (f : g.Fixed Z) (z : Law Z) (x y : V E) :
    Z ∘ g.L x=g.L (Z ∘ x) ∧ Z ∘ g.R x y=g.R (Z ∘ x) (Z ∘ y) := by
  have a := congrArg (fun v : V E => Z ∘ v) (g.left x)
  have b := congrArg (fun v : V E => Z ∘ v) (g.right x y)
  change Z ∘ (g.a • g.L x)=Z ∘ x at a
  change Z ∘ (g.c • g.L x+g.b • g.R x y)=Z ∘ y at b
  rw [dif_smul z,f.a,zero_smul,zero_add] at a
  rw [dif_add z,dif_smul z,dif_smul z,f.b,f.c,zero_smul,zero_smul,zero_add,zero_add] at b
  have v := g.undo a.symm b.symm
  exact ⟨v.1.symm,v.2.symm⟩

lemma Fixed.pair [CharZero E] {A : Axes E}
    (f : g.Fixed Z) (s : A.Fixed Z) (z : Law Z)
    (a : A.n ⋆₃ x=0) (b : A.n ⋆₃ y=0) :
    (Z (A.plus (g.L x))=0 ∧ Z (A.plus (g.R x y))=0 ∧
      Z (A.minus (g.L x))=0 ∧ Z (A.minus (g.R x y))=0) ↔
    Z ∘ x=0 ∧ Z ∘ y=0 := by
  have k := g.stays a b
  rw [s.both z k.1 k.2,(f.differentiate z x y).1,(f.differentiate z x y).2,g.vanish]

end
end Three.RealPhase.Fibre.Mix
