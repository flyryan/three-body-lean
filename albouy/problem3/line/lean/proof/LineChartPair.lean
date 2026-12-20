import LineChartDetermine

/-! Two independent values realize the whole tower of rational functions -/
namespace Three.LineChart
noncomputable section
open ZPlane LinePole LineField Polynomial
variable {k K E L : Type*} [Field k] [Field K] [Field E] [Field L] {j : K →+* L} {x z : L} {D Z U V : L → L} {φ : K[X] →+* E}


structure Free (j : K →+* L) (x z : L) : Prop where
  testimony : ∃ U V : L → L, Law U ∧ Law V ∧ (∀ a, U (j a) = 0) ∧ (∀ a, V (j a) = 0) ∧
    U x ≠ 0 ∧ U z = 0 ∧ V z ≠ 0

structure Placed (j : K →+* L) (x z : L)
    (i : FieldOf K →+* L) (a : FieldOf (FieldOf K) →+* L) : Prop where
  lower : ∀ c, i (scalar K c) = j c
  origin : i (coordinate K) = z
  upper : ∀ c, a (scalar (FieldOf K) c) = i c
  main : a (coordinate (FieldOf K)) = x

lemma Free.exists_pair [CharZero K] (e : Free j x z) :
    ∃ i a, Placed j x z i a := by
  obtain ⟨U,V,u,v,c,b,y,t,r⟩ := e.testimony
  obtain ⟨i,p,q⟩ := embed (show ¬AlgebraicOver j z from fun h => r (h.fixed v b))
  have m : ∀ f, U (i f) = 0 :=
    fixed u (q.symm ▸ t) (fun f => by rw [p,c])
  obtain ⟨a,z',x'⟩ := embed (show ¬AlgebraicOver i x from fun h => y (h.fixed u m))
  exact ⟨i,a,p,q,z',x'⟩

end
end Three.LineChart
