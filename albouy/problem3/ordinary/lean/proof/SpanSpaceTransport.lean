import SpanSpaceState

/-! Reflect any zero-angular state into any prescribed plane without changing the Gram matrix. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


def direction (e : V ℝ) := (len e)⁻¹ • e

lemma unit (z : e≠0) : direction e ⋆₃ direction e=1 := by
  have g := (length_pos_iff e).mpr z
  have a : len e*len e=e ⋆₃ e := Real.mul_self_sqrt (RealPhase.sq_nonneg _)
  rw [direction,mul_dot,dot_mul,←a,inv_mul_cancel_left₀ g,inv_mul_cancel₀ g]

lemma align (x : n ⋆₃ n=1) (y : e ⋆₃ e=1) : mirror (n-e) n=e := by
  by_cases a : n-e=0
  · rw [a,normal_zero,sub_eq_zero.mp a]
  have k : 2*((n-e) ⋆₃ n)=(n-e) ⋆₃ (n-e) := by
    rw [dot_sub,sub_dot,sub_dot,x,y,dot_comm e n]
    ring
  rw [mirror,k,div_self (norm_positive a).ne',one_smul]
  abel

lemma carry (n : V ℝ) (j : Frame.inPlane e r) : Frame.inPlane (mirror n e) (flip n r) := by
  apply columns.mpr
  intro i
  rw [vectors,mirror_dot]
  exact columns.mp j i

theorem transport (v : r∈m.shell h 0) (g : e≠0) :
    ∃ t∈m.shell h 0, Frame.inPlane e t ∧ Shape.gram t=Shape.gram r := by
  obtain ⟨n,a,f⟩ := Trace.state_plane v
  let d := direction n-direction e
  refine ⟨flip d r,level d v,?_,gram d r⟩
  have l : Frame.inPlane (mirror d (direction n)) (flip d r) := carry d (scaled f _)
  have y : mirror d (direction n)=direction e := align (unit a) (unit g)
  rw [y] at l
  have i := scaled l (len e)
  rw [direction,smul_inv_smul₀ ((length_pos_iff _).mpr g)] at i
  exact i

theorem complete_gram (t : ∃ r∈S, area r≠0) (a : saturated m h 0 S) :
    ∀ r∈m.shell h 0, ∃ w∈S, Shape.gram w=Shape.gram r := by
  obtain ⟨v,i,k⟩ := t
  intro r u
  obtain ⟨w,y,j,e⟩ := transport u k
  exact ⟨w,a v i w y (reduce k j),e⟩

end
end Three.SpanSpace
