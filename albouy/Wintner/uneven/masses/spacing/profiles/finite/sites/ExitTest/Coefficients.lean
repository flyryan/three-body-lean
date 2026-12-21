module

public import ExitTest.Realization

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Name Polynomial Set Filter Topology
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι→ℝ} {q v : ℝ → Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}


/-- Evaluate a test at a *constant* parameter vector. Use Y for the
corrected offsets b. Neither the time nor W coordinates are needed. -/
def data (m : ι→ℝ) (u b : Row ι ℝ) : Name ι → ℝ
  | time => 0
  | mass i => m i
  | U i k => u i k
  | Y i k => b i k
  | W _ _ => 0
  | R i j => (len (u j-u i))⁻¹

/-- Formal leading term in L with rational polynomial coefficients. -/
def generic : Name ι → (Algebraic ι)[X]
  | time => 0
  | mass i => C (MvPolynomial.X (mass i))
  | U i k => C (MvPolynomial.X (U i k))
  | Y i k => C (MvPolynomial.X (Y i k)) - C (pull i k) * X
  | W i k => - C (pull i k)
  | R i j => C (MvPolynomial.X (R i j))

def expand (p : Algebraic ι) := MvPolynomial.aeval generic p

lemma data_pull (i : ι) (k : Idx) :
    MvPolynomial.aeval (data m u b) (pull i k) = force m u i k := by
  simp only [pull,force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    map_sum,map_mul,map_pow,map_sub,MvPolynomial.aeval_X,data]

lemma evaluated (p : Algebraic ι) :
    (expand p).map (MvPolynomial.aeval (data m u b) : Algebraic ι →ₐ[ℚ] ℝ).toRingHom =
      MvPolynomial.aeval (boundary m u b) p := by
  let f : Algebraic ι →ₐ[ℚ] ℝ := MvPolynomial.aeval (data m u b)
  have eq : (mapAlgHom f).comp (MvPolynomial.aeval generic) =
      (MvPolynomial.aeval (boundary m u b) : Algebraic ι →ₐ[ℚ] ℝ[X]) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    change (generic i).map f.toRingHom = _
    cases i <;> simp [generic,f,data,boundary,data_pull]
  exact DFunLike.congr_fun eq p

def coefficients (p : Algebraic ι) : List (Algebraic ι) :=
  (List.range ((expand p).natDegree+1)).map (expand p).coeff

lemma agrees_iff (p : Algebraic ι) :
    agrees p m u b ↔ ∀ c ∈ coefficients p, MvPolynomial.aeval (data m u b) c=0 := by
  rw [agrees,←evaluated]
  constructor
  · intro h c hc
    obtain ⟨n,_,rfl⟩:=List.mem_map.mp hc
    have e:=congrArg (fun f : ℝ[X] => f.coeff n) h
    simp only [coeff_map,coeff_zero] at e
    exact e
  intro h
  ext n
  rw [coeff_zero,coeff_map]
  by_cases e : (expand p).natDegree < n
  · rw [coeff_eq_zero_of_natDegree_lt e,map_zero]
  exact h _ (List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩)

def zeros (L : List (Algebraic ι)) (z : Name ι → ℝ) : Prop :=
  ∀ p ∈ L, MvPolynomial.aeval z p = 0

lemma coefficients_iff (L : List (Algebraic ι)) :
    Passes L m u b ↔ zeros (L.flatMap coefficients) (data m u b) := by
  simp only [Passes,agrees_iff,zeros,List.mem_flatMap]
  exact ⟨fun a _ ⟨p,h,e⟩ => a p h _ e,fun a p h c e => a c ⟨p,h,e⟩⟩

end ExitTest
