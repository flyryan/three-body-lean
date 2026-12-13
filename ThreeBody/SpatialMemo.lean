module

public import ThreeBody.SpatialScalars

/-! # Sharing repeated precision requests during the change of coordinates -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

/-- Repeated reads at 32-bit multiples through 4096 share a delayed
computation. Other requests take the original path without a limit. -/
@[noinline] def slots (v : Name) : Array (Thunk Ball) :=
  Array.ofFn fun i : Fin 129 => Thunk.mk fun _ => v (i.val*32)

@[noinline] def reuse (v : Name) (a : Array (Thunk Ball)) : Name := fun n =>
  if n % 32 = 0 then
    if h : n / 32 < a.size then a[n/32].get else v n
  else v n

theorem reuse_eq (v : Name) : reuse v (slots v) = v := by
  funext n
  dsimp only [reuse,slots]
  split
  next h =>
    split
    · rw [Array.getElem_ofFn]
      change v (n/32*32) = v n
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
    rfl
  rfl

@[noinline] def memo (p : Number) : Number :=
  let a := slots p.data
  ⟨reuse p.data a,by dsimp only [a]; rw [reuse_eq];exact p.valid⟩

@[simp] theorem memo_eq (p : Number) : memo p = p := by
  dsimp only [memo]
  congr
  exact reuse_eq _

def memo3 (v : Tri Number) := mapTri memo v
def memo4 (v : Quad Number) := mapQuad memo v

@[simp] theorem memo3_eq (v : Tri Number) : memo3 v = v := by simp [memo3,mapTri]
@[simp] theorem memo4_eq (v : Quad Number) : memo4 v = v := by simp [memo4,mapQuad]

end ThreeBody.Space.Enclosures
