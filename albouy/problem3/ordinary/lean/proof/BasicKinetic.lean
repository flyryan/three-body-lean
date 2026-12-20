import ConeScale

/-! The velocity equation over the real constants and after any
extension field. Its coefficient at the square of the first velocity
is positive. -/
namespace Three
noncomputable section
open MvPolynomial
variable {E : Type} [Field E]

def binaryEnergy (r s t : E) : Poly E :=
  C r*(left E ⋆₃ left E) + C s*(left E ⋆₃ right E) + C t*(right E ⋆₃ right E)

lemma binary_weight (r s t : E) : Hom 2 (binaryEnergy r s t) := by
  have x : WeightV 1 (left E) := fun _ => isHomogeneous_X _ _
  have y : WeightV 1 (right E) := fun _ => isHomogeneous_X _ _
  exact (((x.dot x).C_mul r).add ((x.dot y).C_mul s)).add ((y.dot y).C_mul t)

lemma binary_solve {r : E} (s t : E) (h : r≠0) : Solvable (binaryEnergy r s t) := by
  let x := left E
  let y := right E
  let a := C r*(x 1*x 1+x 2*x 2) + C s*(x 1*y 1+x 2*y 2)+C t*(y ⋆₃ y)
  have u : OmitV (x 1) := omitX (by decide : leadV≠Sum.inl (1:Fin 3))
  have v : OmitV (x 2) := omitX (by decide : leadV≠Sum.inl (2:Fin 3))
  have w (i) : OmitV (y i) := omitX (by intro k;cases k)
  have z : OmitV a :=
    (((omitC r).mul ((u.mul u).add (v.mul v))).add
      ((omitC s).mul ((u.mul (w 1)).add (v.mul (w 2))))).add
        ((omitC t).mul ((((w 0).mul (w 0)).add ((w 1).mul (w 1))).add ((w 2).mul (w 2))))
  refine ⟨_,_,((omitC r⁻¹).mul z).neg,
    ((omitC r⁻¹).mul ((omitC s).mul (w 0))).neg,r⁻¹,isUnit_iff_ne_zero.mpr (inv_ne_zero h),?_⟩
  have l : (C r⁻¹:Poly E)*C r=1 := by rw [←map_mul,inv_mul_cancel₀ h,map_one]
  change x 0*x 0=C r⁻¹*(C r*(x ⋆₃ x)+C s*(x ⋆₃ y)+C t*(y ⋆₃ y))+
    (-(C r⁻¹*a)+x 0 * -(C r⁻¹*(C s*y 0)))
  simp only [a,dot3]
  linear_combination -(x 0)^2*l

lemma binary_map {A : Type} [CommRing A] (k : E →+* A) (r s t : E) :
    MvPolynomial.map k (binaryEnergy r s t)=
      C (k r)*(left A ⋆₃ left A) + C (k s)*(left A ⋆₃ right A) + C (k t)*(right A ⋆₃ right A) := by
  simp [binaryEnergy,dot3,left,right]

namespace RealPhase.Data
variable (m : Data)

def kx := (2:ℝ)⁻¹*m.det⁻¹*(m.m₂⁻¹+m.m₃⁻¹)
def kxy := (2:ℝ)⁻¹*m.det⁻¹*(2*m.m₂⁻¹)
def ky := (2:ℝ)⁻¹*m.det⁻¹*(m.m₁⁻¹+m.m₂⁻¹)
def basicT : Poly ℝ := binaryEnergy m.kx m.kxy m.ky

lemma basic_solves : Solvable m.basicT := by
  apply binary_solve
  exact (mul_pos (mul_pos (by norm_num) (inv_pos.mpr m.det_pos))
    (add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃))).ne'

lemma basic_cast (k : ℝ →+* E) :
    MvPolynomial.map k m.basicT=binaryEnergy (k m.kx) (k m.kxy) (k m.ky) :=
  binary_map k _ _ _

lemma basic_system : MvPolynomial.map constants m.basicT=m.system.kin := by
  rw [m.basic_cast,binaryEnergy,kx,kxy,ky,System.kin,System.first,System.second]
  simp only [map_mul constants,map_add constants,map_ofNat constants,
    map_inv₀ constants m.det,map_inv₀ constants (2:ℝ),m.det_eq,dot_mul,dot_add]
  change C ((2:K)⁻¹*m.system.det⁻¹*(m.system.j+m.system.k))*
    (m.system.vel .x ⋆₃ m.system.vel .x)+C ((2:K)⁻¹*m.system.det⁻¹*(2*m.system.j))*
    (m.system.vel .x ⋆₃ m.system.vel .y)+C ((2:K)⁻¹*m.system.det⁻¹*(m.system.i+m.system.j))*
    (m.system.vel .y ⋆₃ m.system.vel .y)=_
  rw [dot_comm (m.system.vel .y) (m.system.vel .x)]
  simp only [map_add C,map_mul C,map_ofNat C]
  ring

lemma kinetic_solves : Solvable m.system.kin :=
  m.basic_system ▸ m.basic_solves.map constants

lemma basic_value (k : ℝ →+* E) (w : Vel E) :
    eval w (MvPolynomial.map k m.basicT)=(m.kineticSix k).B w w := by
  have x : eval w ∘ left E=xx w := by funext i;simp [left,xx]
  have y : eval w ∘ right E=yy w := by funext i;simp [right,yy]
  rw [m.basic_cast,binaryEnergy]
  simp only [map_add,map_mul,eval_C,map_dot,x,y]
  change _=pairing (k (2:ℝ)⁻¹) (k m.det⁻¹) (k (m.m₂⁻¹+m.m₃⁻¹))
    (k m.m₂⁻¹) (k (m.m₁⁻¹+m.m₂⁻¹)) w w
  simp only [kx,kxy,ky,pairing,dot_mul,dot_add,map_add,map_mul,map_ofNat,dot_comm (yy w) (xx w)]
  ring

theorem basic_prime [CharZero E] (k : ℝ →+* E) : Prime (MvPolynomial.map k m.basicT) := by
  have u : Wide (MvPolynomial.map k m.basicT) := by
    let b : Vel E →ₗ[E] E := LinearMap.proj leadV
    apply (m.kineticSix k).wide b (dvect E leadV) (by change dvect E leadV leadV=1;simp [dvect]) _ 0
    intro w _
    rw [sub_zero,m.basic_value]
  apply u.prime
  rw [m.basic_cast];exact (binary_weight ..).totalDegree_le

#print axioms basic_prime
end RealPhase.Data
end
end Three
