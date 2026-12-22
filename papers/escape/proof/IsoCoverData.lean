import IsoGlobalFinal

/-! A simple-pole presentation for the isosceles covering parameter. -/
namespace Three.IsoCover
noncomputable section
open IsoResidue IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H : E} {N : ℕ} {c : ℕ → E} {a b h u v r s w : K}


def base (φ : K[X] →+* E) (a b : K) : E :=
  φ (C a) + φ (C b)*(φ X + (φ X)⁻¹)

def gap (φ : K[X] →+* E) (u : K) : E := φ (X-C u)

def pair (φ : K[X] →+* E) (u v r : K) : E :=
  φ (C r) * φ X / (gap φ u * gap φ v)

def field (φ : K[X] →+* E) (u v r s : K) : E :=
  pair φ u v r + pair φ 1 (-1) s

def read (a b w : K) : K := a + b*(w+w⁻¹)

structure Fixed (δ : K → K) (a b h u v r s : K) : Prop where
  da : δ a = 0
  db : δ b = 0
  dh : δ h = 0
  du : δ u = 0
  dv : δ v = 0
  dr : δ r = -r
  ds : δ s = -s
  diff : u ≠ v
  nz : u ≠ 0
  nz' : v ≠ 0
  left : u≠1
  right : u≠-1
  left' : v≠1
  right' : v≠-1
  base1 : read a b 1 ≠ 0
  base2 : read a b (-1) ≠ 0
  baseu : read a b u ≠ 0
  basev : read a b v ≠ 0
  origin : b≠0
  width : r≠0
  altitude : s≠0

omit [CharZero K] [CharZero E] in
lemma nzX (i : Function.Injective φ) : φ X≠0 :=
  (map_ne_zero_iff _ i).mpr X_ne_zero

omit [CharZero K] [CharZero E] in
lemma nz_gap (i : Function.Injective φ) (w : K) : gap φ w ≠ 0 :=
  (map_ne_zero_iff _ i).mpr (X_sub_C_ne_zero _)
end
end Three.IsoCover
