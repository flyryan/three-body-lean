import LineChartDerivatives

/-! Realize the two partial derivatives of every rational coefficient along the scaled motion -/
namespace Three.LineChart
noncomputable section
open ZPlane LinePole LineField Polynomial
variable {k K E L : Type*} [Field k] [Field K] [Field E] [Field L] {j : K →+* L} {x z : L} {D Z U V : L → L} {φ : K[X] →+* E}


variable {i : FieldOf K →+* L} {a : FieldOf (FieldOf K) →+* L}
  {δ : FieldOf K → FieldOf K} {S : Subring (FieldOf K)}
  {Y W : FieldOf (FieldOf K) → FieldOf (FieldOf K)} {s : L}

lemma Placed.lower_rule (p : Placed j x z i a) (o : LineAgreement.Origin δ (coordinate K) S)
    (b : ∀ c, δ (scalar K c) = 0) (w : Law V)
    (q : ∀ c, V (j c) = 0) (l : V z = 1) (f : FieldOf K) : V (i f) = i (δ f) := by
  have v : Rule i (V ∘ i) := w.pre i
  have u : Rule i (i ∘ δ) := o.law.post i
  apply unique v u _ _ f
  · rw [Function.comp_apply,Function.comp_apply,p.origin,l,o.dz,map_one]
  intro c
  rw [Function.comp_apply,Function.comp_apply,p.lower,q,b,map_zero]

theorem Placed.rule (p : Placed j x z i a) (o : LineAgreement.Origin δ (coordinate K) S)
    (b : ∀ c, δ (scalar K c) = 0) (t : LineField.Chart (put (FieldOf K)) Y W δ)
    (w : Law V) (q : ∀ c, V (j c) = 0) (l : V z = 1) (u : V x = s)
    (f : FieldOf (FieldOf K)) : V (a f) = a (W f)+s*a (Y f) := by
  have v : Rule a (V ∘ a) := w.pre a
  have y : Rule a (a ∘ Y) := t.dx.post a
  have r : Rule a (a ∘ W) := t.dy.post a
  apply unique v (r.plus (y.scale s)) _ _ f
  · change V (a (coordinate (FieldOf K))) = a (W (put _ X)) + s*a (Y (put _ X))
    rw [p.main,u,t.variable.2,t.variable.1,map_zero,map_one,zero_add,mul_one]
  intro c
  change V (a (scalar (FieldOf K) c)) = a (W (put _ (C c))) + s*a (Y (put _ (C c)))
  rw [p.upper,p.lower_rule o b w q l,(t.value _).2,(t.value _).1,
    map_zero,mul_zero,add_zero]
  exact (p.upper _).symm

end
end Three.LineChart
