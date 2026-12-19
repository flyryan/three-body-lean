module

public import Axis.Axial

/-! Finite groups at a pole. The active denominators vanish together. The rest stay units. -/
@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y t : E} {r s : Γ}


variable {ι : Type} {s₀ : Finset ι} {f g : ι → E}

theorem errors (h : ∀ i∈s₀, v (f i-g i) ≤ r) :
    v (∑ i∈s₀, f i - ∑ i∈s₀, g i) ≤ r := by
  rw [←Finset.sum_sub_distrib]
  exact v.map_sum_le h

theorem locally_fixed (h : Zone v B) (a : x ∈ B) (u : r < 1) (e : v x ≤ r) : x=0 :=
  h.small a (e.trans_lt u)

structure Cluster (ι : Type) {E : Type} [Field E] (B : Subfield E) where
  set : Finset ι
  w : ι → E
  a : ι → E
  p : ι → E
  ne : set.Nonempty
  cap : set.card ≤ 4
  hw : ∀ i∈set, w i ∈ B
  ha : ∀ i∈set, a i ∈ B
  hp : ∀ i∈set, p i ∈ B
  wn : ∀ i∈set, w i ≠ 0
  an : ∀ i∈set, a i ≠ 0
  inj : Set.InjOn p set

structure Rest (ι : Type) {E : Type} [Field E] (B : Subfield E) where
  set : Finset ι
  w : ι → E
  a : ι → E
  b : ι → E
  c : ι → E
  hw : ∀ i∈set, w i ∈ B
  ha : ∀ i∈set, Regular B (a i)
  hb : ∀ i∈set, b i ∈ B
  hc : ∀ i∈set, c i ∈ B
  wn : ∀ i∈set, w i ≠ 0
  inj : (∀ i∈set, b i=a i) → ∀ i∈set, ∀ j∈set, a i ^ 2 = a j ^ 2 → a i*c j = a j*c i → a i≠0 → i=j

namespace Cluster
variable (A : Cluster ι B)

def F (v : Valuation E Γ) (t y : E) :=
  ∑ i∈A.set, A.w i*valA v (A.a i*t) (A.p i*y)
def G (v : Valuation E Γ) (t y : E) :=
  ∑ i∈A.set, (A.w i*A.p i)*gradA v (A.a i*t) (A.p i*y)
def m (j : ℕ) := ∑ i∈A.set, A.w i * A.p i^j
def k (j : ℕ) := ∑ i∈A.set, A.w i * A.a i^j
def Radial := ∀ i∈A.set, A.a i = 1
def Ordinary := ∀ i∈A.set, A.a i * A.p i = 1
theorem m_fixed (j : ℕ) : A.m j∈B :=
  sum_mem (fun i hi => B.mul_mem (A.hw i hi) (B.pow_mem (A.hp i hi) _))
theorem k_fixed (j : ℕ) : A.k j∈B :=
  sum_mem (fun i hi => B.mul_mem (A.hw i hi) (B.pow_mem (A.ha i hi) _))
end Cluster

namespace Rest
variable (R : Rest ι B)

def z (t y : E) (i : ι) := R.a i+(R.b i+R.c i*y)*t
def F (v : Valuation E Γ) (t y : E) :=
  ∑ i∈R.set, R.w i * reg v (R.a i) (R.z t y i)
def G (v : Valuation E Γ) (t y : E) :=
  ∑ i∈R.set, (R.w i*R.c i) * dg v (R.a i) (R.z t y i)
def val₀ := ∑ i∈R.set, R.w i * (R.a i*(1-R.a i^2))
def der₀ := ∑ i∈R.set, R.w i * R.c i
def linear := ∑ i∈R.set, R.w i * R.b i
def m (j : ℕ) := ∑ i∈R.set, (R.w i * R.a i) * η (R.a i)^j
def Radial := ∀ i∈R.set, R.b i = R.a i
theorem val_fixed : R.val₀∈B :=
  sum_mem (fun i hi => B.mul_mem (R.hw i hi) (B.mul_mem (R.ha i hi).mem
    (B.sub_mem B.one_mem (B.pow_mem (R.ha i hi).mem _))))
theorem der_fixed : R.der₀∈B :=
  sum_mem (fun i hi => B.mul_mem (R.hw i hi) (R.hc i hi))
theorem linear_fixed : R.linear∈B :=
  sum_mem (fun i hi => B.mul_mem (R.hw i hi) (R.hb i hi))
theorem m_fixed (j : ℕ) : R.m j∈B :=
  sum_mem (fun i hi => B.mul_mem (B.mul_mem (R.hw i hi) (R.ha i hi).mem)
    (B.pow_mem (R.ha i hi).eta_mem _))
end Rest

structure Conflict (v : Valuation E Γ) (A : Cluster ι B) (R : Rest ι B)
    (ξ y P : E) : Prop where
  h : Zone v B
  bound : A.set.card + R.set.card ≤ 6
  pos : 0 < v ξ
  r : v ξ < 1
  s : v y < 1
  fixed : P ∈ B
  potential : A.F v (ξ^2) y + ξ * (R.F v (ξ^2) y - P) = 0
  gradient : A.G v (ξ^2) y + ξ^3 * R.G v (ξ^2) y = 0

end Axis
