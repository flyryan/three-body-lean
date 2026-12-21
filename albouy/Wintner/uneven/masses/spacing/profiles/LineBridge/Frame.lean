module

public import LineBridge.Mixed
public import LineJet.Eliminate

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open LineJet Strait Beam

def column (U V : ℝ) (x : Label→ℝ) : Row ℝ :=
  triple (shift x) (defect U x/tip U V) (measure (W U V) x/depth U V)

def view (U V : ℝ) (a : Slot) : (Label→ℝ) →ₗ[ℝ] ℝ where
  toFun x := column U V x a
  map_add' x y := by
    cases a <;> simp only [column,triple,shift,defect,measure,Pi.add_apply] <;> ring
  map_smul' c x := by
    cases a <;> simp only [column,triple,shift,defect,measure,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul] <;> ring

def ordered (U V : ℝ) (z : ℝ→ℝ→ℝ) : Label→ℝ :=
  mean (mass U V) (X U V) fun i j=>
    z (rel (X U V) (T U V) i j) (rel (X U V) (Z U V) i j)

def see (U V : ℝ) (a : Slot) : Observe where
  toFun z := view U V a (ordered U V z)
  map_add' x y := by
    rw [←map_add]
    apply congrArg (view U V a)
    funext i
    simp only [ordered,mean,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    rw [RingHom.id_apply,←map_smul]
    apply congrArg (view U V a)
    funext i
    simp only [ordered,mean,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

lemma study_b (E : Env) (b : ℕ) (a : Slot) :
    see U V a (study E (2^b))=column U V (B U V b) a := by
  change view U V a _=view U V a _
  congr 1
  funext i
  simp only [ordered,mean,study,read_pow,read_prime _ Nat.prime_two,B,moment]
  rfl

lemma study_m (E : Env) (b : ℕ) (a : Slot) :
    see U V a (study E (2^b*3))=column U V (mixed U V b) a := by
  change view U V a _=view U V a _
  congr 1
  funext i
  simp only [ordered,mean,study,read_mul,read_pow,read_prime _ Nat.prime_two,
    read_prime _ Nat.prime_three,mixed]
  rfl

end LineBridge
