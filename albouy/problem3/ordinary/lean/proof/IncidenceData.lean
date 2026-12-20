import IncidenceLine

/-! At height five the position ideal has height one and every triangular motion lies in an allowed plane. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


structure Case (m : Data) (h : ℝ) (S : Set Snapshot) : Prop where
  shell : S ⊆ m.shell h 0
  prime : (cartEquations S).IsPrime
  closed : m.algebraicOnEnergy h S
  flow : m.Persists S
  d : (positionEquations S).height=1
  k : (cartEquations S).height=(positionEquations S).height+4

theorem fifth (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (k : (cartEquations S).height=5) :
    ℓ=0 ∧ Case m h S := by
  obtain ⟨rfl,a,i⟩ := fifth_necessary s p k u
  have b := Freedom.lower s p a
  let _ := Tilt.pos_prime s p
  have y : 1≤(positionEquations S).height := by
    obtain ⟨f,z,w⟩ := plane_position i
    have g : positionEquations S≠⊥ := fun e => z (Ideal.mem_bot.mp (e ▸
      (show f∈positionEquations S from w)))
    exact le_add_self.trans (Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr g))
  have e : (positionEquations S).height=1 := by
    rw [k,show (5:ℕ∞)=1+4 by norm_num] at b
    exact le_antisymm ((ENat.add_le_add_iff_right (by norm_num)).mp b) y
  exact ⟨rfl,s,p,c,u,e,by rw [k,e];norm_num⟩

lemma Case.tri (w : Case m h S) : ∃ r∈S, area r≠0 :=
  Sphere.triangle_required w.shell w.prime w.flow w.k

lemma Case.all (w : Case m h S) : Restriction.All (positionEquations S) :=
  Shear.all w.shell w.prime w.flow w.tri w.k

lemma Case.at_line (w : Case m h S) (z : V ℝ) (a b : ℝ) (f : R) (e : f∈positionEquations S) :
    eval (pack (a • z) (b • z)) f=0 :=
  lines (Tilt.pos_prime w.shell w.prime) w.d.le w.all
    (has_snapshot ((same_prime w.shell).mp w.prime)) z a b f e

end
end Three.Incidence
