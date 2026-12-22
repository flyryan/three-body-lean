import SpanSpacePolynomial

/-! Extend linear changes of the position pair across all flattened states of a prime family. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


lemma over_triangle (u : Restriction.All (positionEquations S)) (j : r∈S)
    (n : area r≠0) (l : supported r) (i : Fin 4) (a b c d : ℝ)
    (p : R) (e : p∈positionEquations S) :
    MvPolynomial.eval (blendPair (Shape.vectors r) i a b c d) p=0 := by
  obtain ⟨_,x,t⟩ := l
  have pl := columns.mp (normal x t)
  have g (f g : ℝ) : blend (Shape.vectors r) i f g ⋆₃ area r=0 := by
    rw [blend,add_dot,mul_dot,mul_dot,pl,pl,mul_zero,mul_zero,add_zero]
  have w : (r.1.b-r.1.a) ×₃ (r.1.c-r.1.b)≠0 := n
  obtain ⟨a',b',f⟩ := Sphere.combo w (g a b)
  obtain ⟨c',d',y⟩ := Sphere.combo w (g c d)
  rw [blendPair,f,y]
  exact u.closed (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) (fun _ h => h r j) a' b' c' d' p e

lemma dense (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : ∃ r∈S, area r≠0) (F : Phase)
    (b : ∀ r∈S, area r≠0 → observe (relative r) F=0) :
    F∈equationsOf S := by
  obtain ⟨i,n⟩ := Freedom.tri s a
  have u : normalXY i*F∈equationsOf S := by
    rintro _ ⟨t,k,rfl⟩
    rw [map_mul]
    by_cases z : area t=0
    · rw [show observe (relative t) (normalXY i)=0 from
        congrFun ((read_area (s k).1).trans z) i,zero_mul]
    rw [b t k z,mul_zero]
  exact (((same_prime s).mp p).mem_or_mem u).resolve_left n

lemma over_all (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (z : ∃ r∈S, area r≠0) (u : Restriction.All (positionEquations S))
    (l : ∀ r∈S, supported r) (j : r∈S) (i : Fin 4) (a b c d : ℝ)
    (f : R) (e : f∈positionEquations S) :
    MvPolynomial.eval (blendPair (Shape.vectors r) i a b c d) f=0 := by
  rw [←readTest (s j).1]
  refine dense s p z _ ?_ _ (Set.mem_image_of_mem relative j)
  intro t v n
  rw [readTest (s v).1]
  exact over_triangle u v n (l t v) i a b c d f e

end
end Three.SpanSpace
