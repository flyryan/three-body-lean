module

public import ThreeBody.SpaceDegree

/-! # The 26 real coordinates and their complex extension -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

/-- Roots and momenta, indexed by edge and coordinate, followed by clock
and height. All complex norms below are supremum norms on these entries. -/
abbrev Coord := (Fin 2 × Fin 3 × Fin 4) ⊕ Fin 2
abbrev ComplexState := Coord → ℂ

lemma coord_count : Fintype.card Coord = 26 := by
  simp [Coord]

def take (v : Sphere) (i : Fin 2) (j : Fin 3) : U :=
  let w := if i = 0 then v.1.1 else v.1.2
  if j = 0 then w.1 else if j = 1 then w.2.1 else w.2.2

def sample (v : Sphere) : Coord → ℝ
  | .inl (i,j,k) => take v i j k
  | .inr i => if i = 0 then v.2.1 else v.2.2

def encode : Sphere →L[ℝ] ComplexState := LinearMap.toContinuousLinearMap {
  toFun := fun v i => (sample v i : ℂ)
  map_add' := by
    intro v w
    funext i
    rcases i with ⟨i,j,k⟩ | i
    · fin_cases i <;> fin_cases j <;> simp [sample,take]
    fin_cases i <;> simp [sample]
  map_smul' := by
    intro a v
    funext i
    rcases i with ⟨i,j,k⟩ | i
    · fin_cases i <;> fin_cases j <;> simp [sample,take,Complex.real_smul]
    fin_cases i <;> simp [sample,Complex.real_smul] }

lemma encode_apply (v : Sphere) (i : Coord) : encode v i = (sample v i : ℂ) := rfl

def read4 (v : ComplexState) (i : Fin 2) (j : Fin 3) : U :=
  WithLp.toLp 2 (fun k => (v (.inl (i,j,k))).re)

def read3 (v : ComplexState) (i : Fin 2) : Bodies U :=
  (read4 v i 0,read4 v i 1,read4 v i 2)

def assemble (v : ComplexState) : Sphere :=
  ((read3 v 0,read3 v 1),(v (.inr 0)).re,(v (.inr 1)).re)

def decode : ComplexState →L[ℝ] Sphere := LinearMap.toContinuousLinearMap {
  toFun := assemble
  map_add' := by
    intro x y
    ext i <;> simp [assemble,read3,read4]
  map_smul' := by
    intro a x
    ext i <;> simp [assemble,read3,read4,Complex.real_smul] }

lemma decode_apply (v : ComplexState) : decode v = assemble v := rfl

lemma decode_encode (v : Sphere) : decode (encode v) = v := by
  rw [decode_apply]
  ext i <;> simp [assemble,read3,read4,encode_apply,sample,take]

lemma encode_injective : Function.Injective encode :=
  Function.LeftInverse.injective decode_encode

lemma take_norm (v : Sphere) (i : Fin 2) (j : Fin 3) : ‖take v i j‖ ≤ ‖v‖ := by
  have h : ‖if i = 0 then v.1.1 else v.1.2‖ ≤ ‖v.1‖ := by
    split
    · exact norm_fst_le _
    · exact norm_snd_le _
  refine le_trans ?_ (h.trans (norm_fst_le _))
  let w := if i = 0 then v.1.1 else v.1.2
  change ‖if j = 0 then w.1 else if j = 1 then w.2.1 else w.2.2‖ ≤ ‖w‖
  by_cases hj : j = 0
  · rw [ite_eq_left hj]; exact norm_fst_le w
  rw [ite_eq_right hj]
  by_cases hk : j = 1
  · rw [ite_eq_left hk]; exact (norm_fst_le w.2).trans (norm_snd_le w)
  rw [ite_eq_right hk]
  exact (norm_snd_le w.2).trans (norm_snd_le w)

lemma encode_norm (v : Sphere) : ‖encode v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [encode_apply,Complex.norm_real]
  rcases i with ⟨i,j,k⟩ | i
  · exact (PiLp.norm_apply_le (take v i j) k).trans (take_norm v i j)
  simp only [sample]
  split
  · exact (norm_fst_le _).trans (norm_snd_le _)
  exact (norm_snd_le _).trans (norm_snd_le _)

end ThreeBody.Space
