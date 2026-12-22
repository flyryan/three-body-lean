import PlaceWake

/-! A single free velocity parameter follows from complete ellipses away from the exceptional positions. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ}


lemma basicOpen (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (a : Axes t S) (y : ∃ r∈S, r.2.pair≠0) (b : ∀ r∈S, r.2.pair≠0 →
      (∀ j, Axial.axis t j r.1.pair≠0) → Full S r.1) : ¬algebraicRates S := by
  intro g
  obtain ⟨f,n,r⟩ := rates_finite s p g
  have t' := (same_prime s).mp p
  have v : ∀ r∈S, m.Valid r := fun _ i => (s i).1
  obtain ⟨q,l,j⟩ := a.witness
  obtain ⟨i,o⟩ := Function.ne_iff.mp (j true)
  have z : Axial.axis t true position i∉equationsOf S := by
    intro k
    have f := hom (observe (relative q)) t true position
    rw [read_q (v q l)] at f
    exact o ((congrFun f i).symm.trans (k _ (Set.mem_image_of_mem relative l)))
  obtain ⟨w,x,e⟩ := y
  obtain ⟨d,h⟩ := Function.ne_iff.mp e
  have c : velocity d∉equationsOf S := by
    intro k
    exact h ((congrFun (read_v (v w x)) d).symm.trans (k _ (Set.mem_image_of_mem relative x)))
  rw [Tilt.proj_eq v] at n
  apply t'.mul_notMem (t'.mul_notMem z c) (show embedQ f∉equationsOf S from n)
  rintro _ ⟨r',k,rfl⟩
  rw [map_mul,map_mul,applyQ (v _ k)]
  by_cases f₀ : MvPolynomial.eval r'.1.pair f=0
  · rw [f₀,mul_zero]
  have ot := hom (observe (relative r')) t true position
  rw [read_q (v _ k)] at ot
  rw [show observe (relative r') (velocity d)=r'.2.pair d from congrFun (read_v (v _ k)) _,
    show observe (relative r') (Axial.axis t true position i)=_ from congrFun ot i]
  by_cases h' : r'.2.pair=0
  · rw [h',Pi.zero_apply,mul_zero,zero_mul]
  by_cases t₀ : Axial.axis t true r'.1.pair=0
  · rw [t₀,Pi.zero_apply,zero_mul,zero_mul]
  exact ((b r' k h' (fun l => by cases l;exact base_ne (v _ k) t;exact t₀)).infinite (r _ f₀)).elim

end
end Three.Place
