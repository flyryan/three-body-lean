import TorqueFinal

/-! A direction moving either end while keeping the opposite total edge length stationary to first order. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E} {r f : Edge → E}


lemma shift (n : o≠0) {x y : V E} (u : o ⋆₃ x=0) (w : o ⋆₃ y=0)
    (h : x ×₃ y≠0) :
    ∃ l : V E, o ⋆₃ l=0 ∧ (x+y) ⋆₃ l=0 ∧ x ⋆₃ l≠0 ∧ y ⋆₃ l≠0 := by
  have f : o ×₃ (x ×₃ y)=0 := by
    rw [double_cross,u,w,zero_smul,zero_smul,sub_zero]
  obtain ⟨k,e⟩ := Symmetry.Gram.Coordinates.proportional f (Umbilic.pos n).ne'
  have v : k≠0 := fun a => h (by rw [e,a,zero_smul])
  let l := o ×₃ (x+y)
  have i : (x+y) ⋆₃ l=0 := (dot_comm _ _).trans (cross_dot_r _ _)
  have j : y ⋆₃ l≠0 := by
    dsimp only [l]
    rw [dot_comm,cycle_dot,sum_cross,cross_self,add_zero,e,dot_comm,dot_mul]
    exact mul_ne_zero v (Umbilic.pos n).ne'
  refine ⟨l,(dot_comm _ _).trans (cross_dot_l _ _),i,?_,j⟩
  intro t
  rw [dot_comm,dot_add,dot_comm l x,t,zero_add,dot_comm] at i
  exact j i

lemma subtract_rate (p : Rigidity.Newton m g Q r f) (d : Delta g D)
    (k : D ∘ Q=X-t • Q) (i : Edge) :
    D (r i)=(Rigidity.radial (B i Q) (B i X)-t)*r i := by
  have y : D ∘ B i Q=B i X-t • B i Q := by
    rw [Stretch.diffB d.law,k]
    cases i
    · rfl
    · rfl
    change (Ruler.x X-t • Ruler.x Q)+(Ruler.y X-t • Ruler.y Q)=_ -t • (Ruler.x Q+Ruler.y Q)
    rw [smul_add]
    change _=(Ruler.x X+Ruler.y X)-_
    abel
  rw [scale_rate (p.distinct i) d.law y (p.length i)]
  congr 1
  unfold Rigidity.radial
  rw [dot_sub,dot_mul,sub_div,mul_div_cancel_right₀ _ (p.distinct i)]

end
end Three.Aspect
