import StretchArc

/-! Three positive Newtonian masses cannot all share one acceleration away from collisions. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


lemma apart_force (m : Data) {q : Triple} (a : q.apart) : (m.acceleration q).pair≠0 := by
  have g (x : V ℝ) (y : x≠0) (M : ℝ) (z : 0<M) : 0<m.G*M/(len x)^3 :=
    div_pos (mul_pos m.hG z) (pow_pos (Real.sqrt_pos.mpr (norm_positive y)) _)
  have f {A B C D u v w : ℝ} (p : 0<A) (q : 0<B) (r : 0<C) (s : 0<D)
      (x : A*(v-u)+B*(w-u)=0) (y : C*(w-v)-D*(v-u)=0) : v=u := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (C*A+B*C+B*D)*(v-u)=0 by linear_combination C*x-B*y)).resolve_left
    exact (add_pos (add_pos (mul_pos r p) (mul_pos q r)) (mul_pos q s)).ne'
  intro e
  have k := (m.centered_body (m.centered_force q)).symm
  rw [e] at k
  have b : m.body 0=⟨0,0,0⟩ := by
    have x : edgeAt 0 .x=0 := funext fun i => at_x _ i
    have y : edgeAt 0 .y=0 := funext fun i => at_y _ i
    simp [body,x,y]
  rw [b] at k
  apply a.1.symm
  funext i
  exact f (g _ (sub_ne_zero.mpr a.1.symm) _ m.h₂)
    (g _ (sub_ne_zero.mpr a.2.2.symm) _ m.h₃) (g _ (sub_ne_zero.mpr a.2.1.symm) _ m.h₃)
    (g _ (sub_ne_zero.mpr a.1.symm) _ m.h₁)
    (congrArg (fun r : Triple => r.a i) k) (congrArg (fun r : Triple => r.b i) k)

end
end Three.Stretch
