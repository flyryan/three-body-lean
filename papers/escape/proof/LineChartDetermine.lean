import LineChartVariable

/-! The derivative of a rational expression is determined by its generators -/
namespace Three.LineChart
noncomputable section
open ZPlane LinePole LineField Polynomial
variable {k K E L : Type*} [Field k] [Field K] [Field E] [Field L] {j : K →+* L} {x z : L} {D Z U V : L → L} {φ : K[X] →+* E}


variable {a : FieldOf K →+* L} {P Q : FieldOf K → L}

lemma unique (u : Rule a P) (v : Rule a Q)
    (r : P (coordinate K) = Q (coordinate K)) (s : ∀ c, P (scalar K c) = Q (scalar K c))
    (f : FieldOf K) : P f = Q f := by
  let w := u.minus v
  have y : put K X ∈ w.ker := sub_eq_zero.mpr r
  have i : ∀ c, put K (C c) ∈ w.ker := fun c => sub_eq_zero.mpr (s c)
  exact sub_eq_zero.mp ((parameter K).generate w.field y i f)

lemma fixed (u : Law U) (r : U (a (coordinate K)) = 0)
    (s : ∀ c, U (a (scalar K c)) = 0) (f : FieldOf K) : U (a f) = 0 := by
  have w : Rule a (U ∘ a) := u.pre a
  have y : put K X ∈ w.ker := r
  have i : ∀ c, put K (C c) ∈ w.ker := s
  exact (parameter K).generate w.field y i f

end
end Three.LineChart
