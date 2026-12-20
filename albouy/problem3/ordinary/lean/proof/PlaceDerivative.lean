import PlaceClassify

/-! One derivative handles a zero altitude with nonzero crossing velocity, without primality. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ} {J : V ℝ → V ℝ → Prop}

open MvPolynomial


lemma readAltitude (i : m.Valid r) (t) :
    observe (relative r) ∘ Axial.H t position=Axial.H t r.1.pair := by
  have d := hom (observe (relative r)) t true position
  rw [read_q i] at d
  exact d

lemma rateAltitude (i : m.Valid r) (t) :
    observe (relative r) ∘ (m.derivative ∘ Axial.H t position)=Axial.H t r.2.pair := by
  change observe (relative r) ∘ (m.derivative ∘ Axial.axis t true position)=_
  rw [Axial.diff m.law,show m.derivative ∘ position=velocity from funext m.Dq]
  have d := hom (observe (relative r)) t true velocity
  rw [read_v i] at d
  exact d

lemma through (s : S ⊆ m.shell h 0) (u : m.Persists S) (r₀ : r∈S)
    (l : Axial.H t r.1.pair=0) (x : Axial.H t r.2.pair≠0)
    (G : Phase) (e : ∀ y∈S, Axial.H t y.1.pair≠0 → observe (relative y) G=0) :
    observe (relative r) G=0 := by
  obtain ⟨j,b⟩ := Function.ne_iff.mp x
  have p : Axial.H t position j*G∈equationsOf S := by
    rintro _ ⟨y,i,rfl⟩
    rw [map_mul,show observe (relative y) (Axial.H t position j)=_
      from congrFun (readAltitude (s i).1 t) j]
    by_cases k : Axial.H t y.1.pair=0
    · rw [k,Pi.zero_apply,zero_mul]
    rw [e y i k,mul_zero]
  have d := invariant_set (m:=m) (fun _ i => (s i).1) u _ p
  have f := d _ (Set.mem_image_of_mem relative r₀)
  rw [prodD m.law,map_add,map_mul,map_mul,
    show observe (relative r) (Axial.H t position j)=_ from congrFun (readAltitude (s r₀).1 t) j,
    show observe (relative r) (m.derivative (Axial.H t position j))=_
      from congrFun (rateAltitude (s r₀).1 t) j,l,Pi.zero_apply,zero_mul,add_zero] at f
  exact (mul_eq_zero.mp f).resolve_left b

end
end Three.Place
