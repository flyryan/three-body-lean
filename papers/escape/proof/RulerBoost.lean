import RulerTangent

/-! Adding a multiple of the current position to every velocity. The energy has strictly positive second derivative in this direction. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


open MvPolynomial
def boost := derivVec position
def replaceQ : Phase →+* Phase := eval₂Hom C position
lemma law : Law boost := deriv_law _
lemma coeff (d : domain) : boost (C d)=0 := derivVec_C _ _
lemma coeffQ (d : domain) : replaceQ (C d)=C d := eval₂Hom_C _ _ _
lemma boost_pos : boost ∘ position=0 := funext fun _ => coeff _
lemma boost_vel : boost ∘ velocity=position := funext (derivVec_X position)
lemma pair (e) : boost ∘ edgeV e=edgeP e := by
  rw [←speed_edge,←position_edge]
  have a : ∀ e, boost ∘ sides velocity e=sides (boost ∘ velocity) e := by
    intro j
    cases j
    · rfl
    · rfl
    exact dif_add law _ _
  rw [a,boost_vel]
lemma pairQ (e) : replaceQ ∘ edgeV e=edgeP e := by
  rw [←speed_edge,←position_edge]
  have a : ∀ e, replaceQ ∘ sides velocity e=sides (replaceQ ∘ velocity) e := by
    intro j
    cases j
    · rfl
    · rfl
    exact map_addv _ _ _
  rw [a,show replaceQ ∘ velocity=position from funext fun _ => eval₂Hom_X' _ _ _]
lemma fixed (e) : boost ∘ edgeP e=0 := funext fun _ => coeff _

lemma second (m : Data) : boost (boost m.H)=2*replaceQ m.T := by
  have a : boost ∘ m.P₁=replaceQ ∘ m.P₁ := by
    simp only [Data.P₁,dif_const_smul law (coeff _),dif_add law,pair,smap,map_addv,
      coeffQ,pairQ]
  have b : boost ∘ m.P₂=replaceQ ∘ m.P₂ := by
    simp only [Data.P₂,dif_const_smul law (coeff _),dif_add law,pair,smap,map_addv,
      coeffQ,pairQ]
  have u : boost ∘ (replaceQ ∘ m.P₁)=0 := by
    simp only [Data.P₁,smap,map_addv,coeffQ,pairQ,
      dif_const_smul law (coeff _),dif_add law,fixed,smul_zero,add_zero]
  have v : boost ∘ (replaceQ ∘ m.P₂)=0 := by
    simp only [Data.P₂,smap,map_addv,coeffQ,pairQ,
      dif_const_smul law (coeff _),dif_add law,fixed,smul_zero,add_zero]
  rw [Data.H,law.sub,Data.U,coeff,sub_zero,Data.T,map_mul replaceQ,map_add replaceQ,
    map_dot,map_dot,coeffQ,pairQ,pairQ]
  simp only [prodD law,law.add,coeff,zero_mul,zero_add,dif_dot law,pair,fixed,a,b,
    u,v,zero_dot,dot_zero,add_zero]
  ring

end
end Three.Ruler
