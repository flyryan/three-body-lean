import TiltPlanar

/-! A plane cuts out at least two independent position equations
even if the physical set also satisfies further constraints. -/
namespace Three.RealPhase.Data.Tilt
noncomputable section
open MvPolynomial Restriction Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

lemma pos_prime (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime) :
    (positionEquations S).IsPrime := by
  have q := (same_prime s).mp p
  rw [proj_eq (m:=m) (fun _ j => (s j).1)]
  exact Ideal.comap_isPrime embedQ _


lemma two_dots {J : Ideal R} (q : J.IsPrime) (n : V ℝ)
    (k : (C ∘ n) ⋆₃ (C ∘ n)∉J)
    (x : (C ∘ n) ⋆₃ Xd∈J) (y : (C ∘ n) ⋆₃ Yd∈J) : 2≤J.height := by
  let t : V R := C ∘ n
  change t ⋆₃ t∉J at k
  change t ⋆₃ Xd∈J at x
  change t ⋆₃ Yd∈J at y
  have xz : t ⋆₃ Xd≠0 := by
    intro r
    let E := derivVec (pack t (0 : V R))
    have f : Law E := deriv_law _
    have g : E ∘ t=0 := funext fun i => derivVec_C (pack t (0 : V R)) (n i)
    have h : E ∘ Xd=t := funext fun i => derivVec_X (pack t (0 : V R)) (Sum.inl i)
    have z := congrArg E r
    rw [dif_dot f,g,h,zero_dot,zero_add,f.zero] at z
    exact k (by rw [z];exact J.zero_mem)
  let D := derivVec (pack (0 : V R) t)
  have d : Law D := deriv_law _
  have l : D ∘ t=0 := funext fun i => derivVec_C (pack (0 : V R) t) (n i)
  have u : D ∘ Xd=0 := funext fun i => derivVec_X (pack (0 : V R) t) (Sum.inl i)
  have v : D ∘ Yd=t := funext fun i => derivVec_X (pack (0 : V R) t) (Sum.inr i)
  have m₁ : D (t ⋆₃ Yd)∉J := by rw [dif_dot d,l,v,zero_dot,zero_add];exact k
  have m₂ : D (t ⋆₃ Xd)=0 := by rw [dif_dot d,l,u,zero_dot,dot_zero,zero_add]
  by_contra! b
  have b' : J.height≤1 := (ENat.lt_add_one_iff (by simp)).mp (by rw [show (1:ℕ∞)+1=2 by norm_num];exact b)
  exact m₁ (forced q b' d (core_fixed d m₂ x) xz _ y)

lemma rank (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : onePlane S) : 2≤(positionEquations S).height := by
  obtain ⟨n,j,b⟩ := a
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
  exact two_dots (pos_prime s p) n k x y

end
end Three.RealPhase.Data.Tilt
