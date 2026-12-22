import Jet
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Module.Pi

/-! Three-vector identities. Products are bilinear even over extension fields. -/
namespace Three
noncomputable section
abbrev V (F : Type*) := Fin 3 → F
section Ring
variable {F : Type*} [CommRing F]

def dot3 (a b : V F) := a 0*b 0 + a 1*b 1 + a 2*b 2
def cross (a b : V F) : V F :=
  ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def unit (i : Fin 3) : V F := fun j => if i=j then 1 else 0

scoped infixl:72 " ⋆₃ " => Three.dot3
scoped infixl:73 " ×₃ " => Three.cross

@[simp] lemma dot_unit (x : V F) (i : Fin 3) : x ⋆₃ unit i = x i := by
  fin_cases i <;> simp [dot3,unit]
@[simp] lemma unit_dot (x : V F) (i : Fin 3) : unit i ⋆₃ x = x i := by
  fin_cases i <;> simp [dot3,unit]
@[simp] lemma dot_zero (x : V F) : x ⋆₃ 0 = 0 := by simp [dot3]
@[simp] lemma zero_dot (x : V F) : 0 ⋆₃ x = 0 := by simp [dot3]
lemma dot_comm (x y : V F) : x ⋆₃ y = y ⋆₃ x := by unfold dot3;ring
lemma dot_add (x y z : V F) : x ⋆₃ (y+z) = x ⋆₃ y + x ⋆₃ z := by
  simp [dot3];ring
lemma add_dot (x y z : V F) : (x+y) ⋆₃ z = x ⋆₃ z + y ⋆₃ z := by
  simp [dot3];ring
lemma dot_sub (x y z : V F) : x ⋆₃ (y-z) = x ⋆₃ y - x ⋆₃ z := by
  simp [dot3];ring
lemma sub_dot (x y z : V F) : (x-y) ⋆₃ z = x ⋆₃ z - y ⋆₃ z := by
  simp [dot3];ring
lemma dot_mul (x y : V F) (r : F) : x ⋆₃ (r • y) = r*(x ⋆₃ y) := by
  simp [dot3];ring
lemma mul_dot (x y : V F) (r : F) : (r • x) ⋆₃ y = r*(x ⋆₃ y) := by
  simp [dot3];ring
lemma cross_dot_l (x y : V F) : (x ×₃ y) ⋆₃ x = 0 := by simp [dot3,cross];ring
lemma cross_dot_r (x y : V F) : (x ×₃ y) ⋆₃ y = 0 := by simp [dot3,cross];ring

lemma cross_sq (x y : V F) :
    (x ×₃ y) ⋆₃ (x ×₃ y) = x ⋆₃ x * (y ⋆₃ y) - (x ⋆₃ y)^2 := by
  simp [dot3,cross]
  ring

lemma map_dot {R : Type*} [CommRing R] (f : F →+* R) (x y : V F) :
    f (x ⋆₃ y) = (f ∘ x) ⋆₃ (f ∘ y) := by simp [dot3]

lemma map_cross {R : Type*} [CommRing R] (f : F →+* R) (x y : V F) :
    f ∘ (x ×₃ y) = (f ∘ x) ×₃ (f ∘ y) := by
  funext i
  fin_cases i <;> simp [cross]

end Ring
variable {F : Type*} [Field F]

lemma exists_coord {x : V F} (h : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! e
  exact h (funext e)

/-- A linear form vanishing on the kernel of another is proportional to it. -/
lemma ann {a b : V F} (h : ∀ z, a ⋆₃ z = 0 → b ⋆₃ z = 0) :
    ∃ t : F, b=t • a := by
  by_cases ha : a=0
  · refine ⟨0,?_⟩
    funext i
    simpa using h (unit i) (by simp [ha])
  obtain ⟨i,hi⟩ := exists_coord ha
  refine ⟨b i/a i,?_⟩
  funext j
  have eq := h (a i • unit j - a j • unit i) (by
    rw [dot_sub,dot_mul,dot_mul,dot_unit,dot_unit];ring)
  rw [dot_sub,dot_mul,dot_mul,dot_unit,dot_unit] at eq
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp
  linear_combination eq

lemma dot_choose {a : V F} (ha : a ≠ 0) (v : F) : ∃ z : V F, a ⋆₃ z = v := by
  obtain ⟨i,hi⟩ := exists_coord ha
  exact ⟨(v/a i) • unit i,by rw [dot_mul,dot_unit,div_mul_cancel₀ _ hi]⟩

namespace Jet
variable (J : Jet F) {a a' b b' : V F} {t u : F}

def vec (a a' : V F) := ∀ i, J.atPair (a i) (a' i)
lemma vzero : J.vec 0 0 := fun _ => J.zero
lemma vadd (ha : J.vec a a') (hb : J.vec b b') : J.vec (a+b) (a'+b') :=
  fun i => J.add (ha i) (hb i)
lemma vsub (ha : J.vec a a') (hb : J.vec b b') : J.vec (a-b) (a'-b') :=
  fun i => J.sub (ha i) (hb i)
lemma vmul (ht : J.atPair t u) (ha : J.vec a a') : J.vec (t • a) (u • a + t • a') :=
  fun i => J.mul ht (ha i)
lemma vleft (ht : J.atPair t 0) (ha : J.vec a a') : J.vec (t • a) (t • a') :=
  fun i => J.left ht (ha i)
lemma vdot (ha : J.vec a a') (hb : J.vec b b') :
    J.atPair (a ⋆₃ b) (a' ⋆₃ b+a ⋆₃ b') := by
  convert J.add (J.add (J.mul (ha 0) (hb 0)) (J.mul (ha 1) (hb 1))) (J.mul (ha 2) (hb 2))
    using 1 <;> unfold dot3 <;> ring
lemma vcross (ha : J.vec a a') (hb : J.vec b b') :
    J.vec (a ×₃ b) ((a' ×₃ b)+(a ×₃ b')) := by
  have gen (i j : Fin 3) : J.atPair (a i*b j-a j*b i)
      ((a' i*b j-a' j*b i)+(a i*b' j-a j*b' i)) := by
    convert J.sub (J.mul (ha i) (hb j)) (J.mul (ha j) (hb i)) using 1
    ring
  intro i
  fin_cases i
  · exact gen 1 2
  · exact gen 2 0
  · exact gen 0 1
lemma vvanish (ha : J.vec a a') (k : a=0) : a'=0 :=
  funext (fun i => J.vanishes (ha i) (congrFun k i))
lemma vkeep [CharZero F] {r : F} (hr : J.atPair (r*r) 0) (ha : J.vec a a') :
    (J.withRoot r hr).vec a a' := fun i => J.keep hr (ha i)
lemma vintofrac (ha : J.vec a a') : J.fractions.vec a a' := fun i => J.intoFrac (ha i)
end Jet

/-- A plane in 3-space does not fit in a line. The hypothesis is stated
with two-by-two minors to allow a zero vector as the claimed direction. -/
lemma kernel_line {d g : V F}
    (h : ∀ z : V F, g ⋆₃ z = 0 → ∀ i j, d i*z j = d j*z i) : d=0 := by
  by_cases hg : g=0
  · have hz (i j : Fin 3) (ne : j ≠ i) : d i = 0 := by
      simpa [unit,ne] using h (unit j) (by simp [hg]) i j
    funext i
    fin_cases i
    · exact hz 0 1 (by decide)
    · exact hz 1 2 (by decide)
    · exact hz 2 0 (by decide)
  obtain ⟨k,hk⟩ := exists_coord hg
  have aux (i j : Fin 3) (ki : k≠i) (kj : k≠j) (ij : i≠j) : d i=0 := by
    have t := h (g k • unit j - g j • unit k)
      (by rw [dot_sub,dot_mul,dot_mul,dot_unit,dot_unit];ring) i j
    simp [unit,ki,kj,Ne.symm ij] at t
    exact t.resolve_right hk
  have dk (i j : Fin 3) (ki : k≠i) (kj : k≠j) (ij : i≠j) : d k=0 := by
    have t := h (g k • unit i - g i • unit k)
      (by rw [dot_sub,dot_mul,dot_mul,dot_unit,dot_unit];ring) k i
    simp [unit,ki,aux i j ki kj ij] at t
    exact t.resolve_right hk
  have finish (i j : Fin 3) (ki : k≠i) (kj : k≠j) (ij : i≠j)
      (all : ∀ l, l=k ∨ l=i ∨ l=j) : d=0 := by
    funext l
    rcases all l with rfl | rfl | rfl
    · exact dk i j ki kj ij
    · exact aux _ _ ki kj ij
    · exact aux _ _ kj ki (Ne.symm ij)
  fin_cases k
  · exact finish 1 2 (by decide) (by decide) (by decide) (by decide)
  · exact finish 2 0 (by decide) (by decide) (by decide) (by decide)
  · exact finish 0 1 (by decide) (by decide) (by decide) (by decide)
end
end Three
