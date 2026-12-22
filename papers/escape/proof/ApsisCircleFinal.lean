import ApsisCircleRational

/-! A nonconstant vector on a fixed real circle specializes to every point of the circle. -/
namespace Three.ApsisCircle
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Filter Polynomial
variable {E : Type} [Field E] {c : ℝ →+* E} {x : E} {U : Ultrafilter State}


theorem circle {A : V (K U)} {B H : V ℝ} (n : H≠0) (a : ∀ d : V ℝ, A≠embed U ∘ d)
    (h : (embed U ∘ H) ⋆₃ A=0) (j : H ⋆₃ B=0) (e : A ⋆₃ A=embed U (B ⋆₃ B)) :
    ∃ l : Place.Link (embed U) (embed U), l.vec A (embed U ∘ B) := by
  have m : embed U ∘ H≠0 := by
    intro z
    exact n (funext fun i => (map_eq_zero_iff (embed U) (embed U).injective).mp (congrFun z i))
  have k : A+(embed U ∘ B) ≠0 := by
    intro b
    apply a (-B)
    rw [eq_neg_of_add_eq_zero_left b]
    exact funext fun i => (map_neg (embed U) (B i)).symm
  have p : (embed U ∘ H) ⋆₃ (embed U ∘ B)=0 := by rw [←map_dot,j,map_zero]
  rw [map_dot] at e
  obtain ⟨s,f⟩ := parameter m k h p e
  obtain ⟨l,r⟩ := send (free a f) 0
  refine ⟨l,?_⟩
  have b : l.vec (embed U ∘ B) (embed U ∘ B) := fun _ => l.const _
  have o : l.vec (embed U ∘ H) (embed U ∘ H) := fun _ => l.const _
  have u := Hodograph.link_resolvent l.one r o (Hodograph.link_resolvent l.one r o b)
  rw [←f,Hodograph.evaluate,Hodograph.evaluate,one_smul,one_smul] at u
  have v := l.plus l.one (l.times (l.times r r) (l.dot o o))
  rw [zero_mul,zero_mul,add_zero,←sq] at v
  apply Hodograph.weighted v one_ne_zero
  rw [one_smul]
  exact u

end
end Three.ApsisCircle
