import SampleLimitFinal

/-! A real function is represented by a polynomial measurement with existential auxiliary variables. -/
namespace Three.SampleTerm
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit
variable {ι κ ν : Type}


abbrev Signal (ι : Type) := ℝ → ℝ → (ι → ℝ) → ℝ

def val (s t : ℝ) (x : ι → ℝ) : Equation ι →+* ℝ :=
  eval₂Hom (read (atClock s) t) x

@[simp]
theorem constant (s t : ℝ) (x : ι → ℝ) (r : ℝ) :
    val s t x (C (Polynomial.C (Polynomial.C r))) = r := by
  rw [val,eval₂Hom_C,read_C,atClock,read_C,RingHom.id_apply]

@[simp]
theorem coord (s t : ℝ) (x : ι → ℝ) (i : ι) : val s t x (X i) = x i :=
  eval₂Hom_X' _ _ _

def lift (j : κ → ν) (p : Equation (ι ⊕ κ)) : Equation (ι ⊕ ν) :=
  rename (Sum.map id j) p

lemma project (s t : ℝ) (x : ι → ℝ) (w : ν → ℝ) (j : κ → ν) (p : Equation (ι ⊕ κ)) :
    val s t (Sum.elim x w) (lift j p) = val s t (Sum.elim x (w ∘ j)) p := by
  rw [lift,val,eval₂Hom_rename,val]
  have e : Sum.elim x w ∘ Sum.map id j = Sum.elim x (w ∘ j) := by
    funext i
    cases i <;> rfl
  rw [e]

structure Models (f : Signal ι) (p z : Equation (ι ⊕ κ)) : Prop where
  feasible (s t : ℝ) (x : ι → ℝ) : ∃ w, val s t (Sum.elim x w) p = 0
  sound {s t : ℝ} {x : ι → ℝ} {w : κ → ℝ} :
    val s t (Sum.elim x w) p = 0 → val s t (Sum.elim x w) z = f s t x

def Term (f : Signal ι) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (p z : Equation (ι ⊕ κ)), Models f p z

lemma sqs (u v : ℝ) : u^2+v^2=0 ↔ u=0 ∧ v=0 := by
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg u,sq_nonneg v]
  rintro ⟨rfl,rfl⟩
  norm_num

end
end Three.SampleTerm
