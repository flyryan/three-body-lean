import AxialPhysical

/-! A vertical velocity rescaling differentiates energy to twice the kinetic
energy times the rescaling coefficient. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] {φ : Phase →+* E} {Y Z : Phase → E}

open MvPolynomial
def dilate := derivVec velocity
lemma dl : Law dilate := deriv_law _
lemma constant (d : domain) : dilate (C d)=0 := derivVec_C _ _
lemma speeds (e) : dilate ∘ edgeV e=edgeV e := by
  cases e
  · exact funext fun i => derivVec_X _ (Sum.inl i)
  · exact funext fun i => derivVec_X _ (Sum.inr i)
  funext i
  exact (dl.add (velocity (Sum.inl i)) (velocity (Sum.inr i))).trans
    (congrArg₂ (·+·) (derivVec_X velocity (Sum.inl i)) (derivVec_X velocity (Sum.inr i)))

lemma kinetic (m : Data) : dilate m.H=2*m.T := by
  have a : dilate ∘ m.P₁=m.P₁ := by
    simp only [Data.P₁,dif_const_smul dl (constant _),dif_add dl,speeds]
  have b : dilate ∘ m.P₂=m.P₂ := by
    simp only [Data.P₂,dif_const_smul dl (constant _),dif_add dl,speeds]
  rw [Data.H,dl.sub,Data.U,constant,sub_zero,Data.T,prodD dl,constant,dl.add,
    dif_dot dl,dif_dot dl,speeds,speeds,a,b]
  ring

structure Vertical (m : Data) (φ : Phase →+* E) (Y : Phase → E) : Prop where
  rule : Rule φ Y
  base : ∀ r, Y (sc r)=0
  fixed : ∀ i, Y (position i)=0
  energy : Y m.H=0

variable {m : Data} {c : E}

lemma Vertical.minus (u : Vertical m φ Y) (v : Vertical m φ Z) (t : E) :
    Vertical m φ (fun p => Y p-t*Z p) :=
  ⟨u.rule.minus (v.rule.scale t),fun r => by rw [u.base,v.base,mul_zero,sub_zero],
    fun i => by rw [u.fixed,v.fixed,mul_zero,sub_zero],
    by rw [u.energy,v.energy,mul_zero,sub_zero]⟩

lemma Vertical.kill (u : Vertical m φ Y) (a : Y ∘ velocity=0) : ∀ x, Y x=0 :=
  determined u.rule u.base u.fixed (congrFun a)

lemma Vertical.block [CharZero E] (u : Vertical m φ Y) (n : φ m.T≠0)
    (d : Y ∘ velocity=c • (φ ∘ velocity)) : c=0 := by
  have e := determined (u.rule.minus ((dl.post φ).scale c))
    (fun r => by
      change Y (sc r)-c*φ (dilate (sc r))=0
      rw [u.base,show dilate (sc r)=0 from constant _,map_zero,mul_zero,sub_zero])
    (fun i => by
      change Y (position i)-c*φ (dilate (position i))=0
      rw [u.fixed,show dilate (position i)=0 from constant _,map_zero,mul_zero,sub_zero])
    (fun i => by
      change Y (velocity i)-c*φ (dilate (velocity i))=0
      rw [show dilate (velocity i)=velocity i from derivVec_X _ i]
      exact sub_eq_zero.mpr (congrFun d i)) m.H
  change Y m.H-c*φ (dilate m.H)=0 at e
  rw [u.energy,kinetic,map_mul,map_ofNat,zero_sub,neg_eq_zero] at e
  exact (mul_eq_zero.mp e).resolve_right (mul_ne_zero two_ne_zero n)

end
end Three.Axial
