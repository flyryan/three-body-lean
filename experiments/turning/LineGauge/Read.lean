module

public import LineGauge.Pitch

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

/-! Reconstruction from the six forces on edges. The exponents are
ordinary natural powers, including when a coordinate vanishes. -/
namespace Model
variable {R : Type} [CommRing R]

def base (M : Table R) (d : R) (i j : ℕ) : Row R :=
  let n:=i+2*j
  triple (d^n*M i j .first) (d^(n-1)*M i j .second)
    (if n=1 then 1 else d^(n-2)*M i j .third)

def push (d : R) (v : Row R) : Row R :=
  triple (v .first) (d*v .second) (d^2*v .third)

def read (M : Table R) (p d a v : R) : ℕ → ℕ → ℕ → ℕ → Row R
  | 0,0,k,l => base M d k l
  | 0,j+1,k,l =>
      a • read M p d a v 0 j k l + v • read M p d a v 0 j (k+1) l +
        read M p d a v 0 j k (l+1)
  | i+1,j,k,l =>
      p • read M p d a v i j k l + read M p d a v i j (k+1) l
termination_by i j _ _ => i+j

def unpack (p a v : R) (t : Row R) : Row R :=
  let u:=t .second - v*t .third
  triple (t .first-p*u-a*t .third) u (t .third)

def form (M : Table R) (p d a v : R) (i j : ℕ) : Row R :=
  unpack p a v (read M p d a v i j 0 0)

lemma linear (d : R) (x y : Row R) : push d (x+y)=push d x+push d y := by
  funext c
  cases c <;> simp [push,triple,mul_add]

lemma factor (d p : R) (x : Row R) : push d (p • x)=p • push d x := by
  funext c
  cases c <;> simp [push,triple] <;> ring

lemma initial (M : Table R) (d : R)
    (h : M 0 0=triple (-1) 0 0) (f : M 1 0 .third=d) (k l : ℕ) :
    push d (base M d k l)=d^(k+2*l) • M k l := by
  by_cases z : k+2*l=0
  · obtain ⟨rfl,rfl⟩ : k=0 ∧ l=0 := by omega
    funext c
    cases c <;> simp [base,push,h,triple]
  by_cases t : k+2*l=1
  · obtain ⟨rfl,rfl⟩ : k=1 ∧ l=0 := by omega
    funext c
    cases c <;> simp [base,push,f,triple];ring
  have x : d*d^(k+2*l-1)=d^(k+2*l) := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k+2*l)]
  have y : d^2*d^(k+2*l-2)=d^(k+2*l) := by
    rw [←pow_add,show 2+(k+2*l-2)=k+2*l by omega]
  funext c
  cases c <;> simp [push,base,triple,t,←mul_assoc,x,y]

end Model

end
end LineGauge
