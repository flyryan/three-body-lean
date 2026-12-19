module

public import Four.Model

/-! Chart changes and the normalized squared length of a chord. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F ι : Type} [Field F] {D : Derivation ℤ F F}
  {q : Row ι F} {x y : V F} {a b : ι → F}

theorem chart_from_point {o : V F} (h : x ⨯₃ y ≠ 0)
    (ha : ∀ i, a i ∈ still D) (hb : ∀ i, b i ∈ still D)
    (rep : ∀ i, q i-o = a i • x + b i • y) : Chart D q x y a b := by
  refine ⟨h,ha,hb,?_⟩
  intro i j
  rw [←sub_sub_sub_cancel_right (q i) (q j) o,rep,rep]
  module

theorem Chart.reframe (s : Chart D q x y a b) {i j k : ι}
    (h : (q j - q i) ⨯₃ (q k - q i) ≠ 0) :
    ∃ c d : ι → F, Chart D q (q j-q i) (q k-q i) c d ∧
      (∀ l, q l - q i = c l • (q j-q i) + d l • (q k-q i)) := by
  let u (l) := a l - a i
  let v (l) := b l - b i
  let det (r t) := u r * v t - v r * u t
  have mem (r t) : det r t ∈ still D := by
    have p (l) : u l ∈ still D := (still D).sub_mem (s.da l) (s.da i)
    have z (l) : v l ∈ still D := (still D).sub_mem (s.db l) (s.db i)
    exact (still D).sub_mem ((still D).mul_mem (p r) (z t)) ((still D).mul_mem (z r) (p t))
  have repr (r) : q r-q i = u r • x + v r • y := s.repr _ _
  have ne : det j k ≠ 0 := fun eq => h (by
    rw [repr,repr k,chart_cross,show u j*v k - v j*u k = 0 from eq,zero_smul])
  let c (l) := det l k / det j k
  let d (l) := det j l / det j k
  have e (l) : q l - q i = c l • (q j-q i) + d l • (q k-q i) := by
    rw [repr,repr j,repr k]
    ext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,c,d]
    field_simp
    unfold det
    ring
  exact ⟨c,d,chart_from_point h (fun l => (still D).div_mem (mem _ _) (mem _ _))
    (fun l => (still D).div_mem (mem _ _) (mem _ _)) e,e⟩

theorem Chart.off (s : Chart D q x y a b) (i j) :
    x ⨯₃ (q j - q i) = 0 ↔ b j - b i = 0 := by
  rw [s.repr,map_add,map_smul,map_smul,cross_self,smul_zero,zero_add,smul_eq_zero]
  exact or_iff_left s.free

variable [LinearOrder F] [IsStrictOrderedRing F] [Roots F]

def Bcoef (x y : V F) := (x ⬝ᵥ y) / (x ⬝ᵥ x)
def Ccoef (x y : V F) := (y ⬝ᵥ y) / (x ⬝ᵥ x)

theorem Chart.square (s : Chart D q x y a b) (i j) :
    (len (q j - q i) / len x)^2 =
      form (Bcoef x y) (Ccoef x y) (a j-a i) (b j-b i) := by
  rw [div_pow,len_sq,len_sq,s.repr]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm y x,Bcoef,Ccoef,form]
  have := (dot_pos (free_left s.free)).ne'
  field_simp
  ring

end Four
