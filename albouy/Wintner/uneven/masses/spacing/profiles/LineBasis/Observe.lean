module

public import LineBasis.Reconstruct

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam

namespace Axes
variable {A : Axes}

open Strait
variable (A)
def ordered (z : ℝ→ℝ→ℝ) : Label→ℝ :=
  mean (A.mass) (A.X) fun i j=>
    z (rel (A.X) (A.T) i j) (rel (A.X) (A.Z) i j)

def see (a : Slot) : Observe where
  toFun z := A.view a (A.ordered z)
  map_add' x y := by
    rw [←map_add]
    apply congrArg (A.view a)
    funext i
    simp only [ordered,mean,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    rw [RingHom.id_apply,←map_smul]
    apply congrArg (A.view a)
    funext i
    simp only [ordered,mean,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def data (a p w s c : ℝ) : LineJet.Data :=
  ⟨a,p,s,c,w,A.rate,A.see⟩

def sample (b d : ℕ) : Row ℝ :=
  A.column (Strait.mean A.mass A.X fun i j =>
    (rel A.X A.T i j)^b*(rel A.X A.Z i j)^d)

lemma study_two (E : Env) (b d : ℕ) (a : Slot) :
    A.see a (study E (2^b*3^d))=A.sample b d a := by
  change A.view a _=A.view a _
  congr 1
  funext i
  simp only [ordered,mean,study,read_mul,read_pow,read_prime _ Nat.prime_two,
    read_prime _ Nat.prime_three]
  rfl
end Axes

end LineBasis
