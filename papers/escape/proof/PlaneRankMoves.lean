import PlaneRankCore

/-! An ordinary plane supplies the four infinitesimal column changes. -/
namespace Three.PlaneRank
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Frame RealPhase.Fibre SpinRead MvPolynomial
variable {E : Type} [Field E] [CharZero E] {m : Data} {h : ℝ} {ℓ : V ℝ}
  {φ : Phase →+* E} {S : Set Snapshot} {A : Fibre.Axes E}


lemma changes (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (ht : (positionEquations S).height≤2) (f : onePlane S) (a c l z : ℝ) :
    Restriction.Holds (positionEquations S) a c l z := by
  obtain ⟨n,j,b⟩ := f
  let t : V R := C ∘ n
  have e (x : Idx → ℝ) : eval x ∘ t=n := funext fun _ => eval_C _
  have k : t ⋆₃ t∉positionEquations S := by
    obtain ⟨r,i⟩ := has_snapshot ((same_prime s).mp p)
    intro h
    have z := h r i
    rw [map_dot,e] at z
    exact (norm_positive j).ne' z
  have y : t ⋆₃ Yd∈positionEquations S := by
    intro r i
    rw [pair_eq,map_dot,e,show eval (pack (r.1.b-r.1.a) (r.1.c-r.1.b)) ∘ Yd=r.1.c-r.1.b
      from funext fun _ => eval_X _,dot_comm]
    exact (b r i).2.1
  have x : t ⋆₃ Xd∈positionEquations S := by
    intro r i
    rw [pair_eq,map_dot,e,show eval (pack (r.1.b-r.1.a) (r.1.c-r.1.b)) ∘ Xd=r.1.b-r.1.a
      from funext fun _ => eval_X _,dot_comm]
    exact (b r i).1
  exact stable (Tilt.pos_prime s p) ht k x y

omit [CharZero E] in
lemma gram (w : Ruler.At m h ℓ S φ) (a : ∃ r∈S, area r≠0) :
    (first φ ×₃ second φ) ⋆₃ (first φ ×₃ second φ)≠0 := by
  change ((φ ∘ Xcol) ×₃ (φ ∘ Ycol)) ⋆₃ ((φ ∘ Xcol) ×₃ (φ ∘ Ycol))≠0
  rw [←map_cross,←map_dot]
  rintro e
  obtain ⟨r,l,b⟩ := a
  have s := (w.vanishes (normalXY ⋆₃ normalXY)).mp e _ (Set.mem_image_of_mem relative l)
  rw [map_dot,read_area (w.valid _ l)] at s
  exact (norm_positive b).ne' s

omit [CharZero E] in
lemma span {u v w : V E} (h : (u ×₃ v) ⋆₃ w=0) (n : (u ×₃ v) ⋆₃ (u ×₃ v)≠0) :
    ∃ a b : E, w-a • u-b • v=0 := by
  let d := (u ×₃ v) ⋆₃ (u ×₃ v)
  have k : d≠0 := n
  let a := (u ⋆₃ w)*(v ⋆₃ v)-(v ⋆₃ w)*(u ⋆₃ v)
  let b := (v ⋆₃ w)*(u ⋆₃ u)-(u ⋆₃ w)*(v ⋆₃ u)
  refine ⟨a/d,b/d,?_⟩
  have t := spatial_basis u v (u ×₃ v) w
  rw [h,zero_smul,add_zero,double_cross,cross_double] at t
  apply (smul_eq_zero.mp (show d • (w-(a/d) • u-(b/d) • v)=0 from ?_)).resolve_left k
  change d • w=_ at t
  rw [smul_sub,smul_sub,t,smul_smul d (a/d),smul_smul d (b/d),
    mul_div_cancel₀ _ k,mul_div_cancel₀ _ k]
  funext i
  simp only [a,b,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  ring


end
end Three.PlaneRank
