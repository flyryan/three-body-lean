module

public import ThreeBody.SpatialTripleLimitAccuracy
public import ThreeBody.SpatialShearPackets
public import ThreeBody.SpatialNamesReserve

/-! # A primitive recursive source of rational velocities for the equilateral launch -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

/-- A pair of rational numbers with one positive denominator.
The three vectors are linear combinations of integer vectors. -/
abbrev Packet := ℕ × ℕ × ℕ

def packet (c : Code) (n : ℕ) : Packet :=
  let k := Names.mid c n
  let d := 2^n
  (2*k*k,32*k*d,256*d*d+k*k)

def decode (p : Packet) : Triple3 :=
  speed (1-(p.1:ℝ)/p.2.2) ((p.2.1:ℝ)/p.2.2)

theorem primitive : Primrec₂ packet := by
  have hk : Primrec (fun a : Code × ℕ => Names.mid a.1 a.2) := Names.primitive
  have hd : Primrec (fun a : Code × ℕ => (2:ℕ)^a.2) :=
    Tidal.Shear.Example.Program.binary.comp Primrec.snd
  have prod (u : ℕ) := Primrec.nat_mul.comp (Primrec.const u) hk
  have hb := Primrec.nat_mul.comp (Primrec.const 256) hd
  exact (Primrec.nat_mul.comp (prod 2) hk).pair
    ((Primrec.nat_mul.comp (prod 32) hd).pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hb hd) (Primrec.nat_mul.comp hk hk)))

lemma positive (c : Code) (n : ℕ) : 0<(packet c n).2.2 := by
  simp only [packet]
  positivity

lemma formula (k d : ℕ) (hd : 0<d) :
    decode (2*k*k,32*k*d,256*d*d+k*k)=shot ((k:ℝ)/d) := by
  have hp : 0 < 256*(d:ℝ)*d+(k:ℝ)*k := by positivity
  simp only [decode,shot,α,β]
  push_cast
  congr 1 <;> field_simp <;> ring

def input (c : Code) := shot (Names.value c)
def approx (c : Code) (n : ℕ) := Enclosures.read n (Names.mid c n)

lemma decode_packet (c : Code) (n : ℕ) : decode (packet c n)=shot (approx c n) := by
  rw [packet]
  rw [formula _ _ (by positivity)]
  simp only [approx,Enclosures.read,Enclosures.gap,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,
    one_mul,inv_pow,div_eq_mul_inv]

end TripleLimit
end ThreeBody.Space
