module

public import LinePack.Operations

@[expose] public section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [CommRing K]

/- Each coefficient in the seed is a small element of the prime field.
There are no division steps in the body or determinant calculation. -/
variable {s : Site} {X : List K}
def encode (s : Site) (r : F) := scalar s r.val

lemma send (s : Site) (X : List K) (f : F →+* K) (r : F) :
    Sound X (encode s r) (f r) := by
  apply (const s X (r.val:ℤ)).congr
  rw [Int.cast_natCast,←map_natCast f,ZMod.natCast_zmod_val]

def program (d : Seed F) (a e u z : Cell s) : Seed (Cell s) where
  X i:=encode s (d.X i)
  U i:=e * encode s (d.U i)
  V i:=u * encode s (d.X i) + e * encode s (d.V i)
  μ i:=encode s (d.μ i)
  cube i j:=encode s (d.cube i j)
  sq i j:=encode s (d.sq i j)
  a:=a
  w:=z
  gain i:=encode s (d.gain i)
  drift i:=encode s (d.drift i)
  slope i j:=encode s (d.slope i j)

variable {a e u z : Cell s} {A E U Z : K}

theorem compute (f : F →+* K) (d : Seed F) (ha : Sound X a A) (he : Sound X e E)
    (hu : Sound X u U) (hz : Sound X z Z) (n : ℕ) :
    Sound X (output (program d a e u z) n) (output ((d.map f).change A E U Z) n) := by
  have w : Paired (link s X) (program d a e u z) ((d.map f).change A E U Z) n :=
    ⟨fun i=>send s X f (d.X i),fun i=>he.mul (send s X f (d.U i)),
      fun i=>(hu.mul (send s X f (d.X i))).add (he.mul (send s X f (d.V i))),
      fun i=>send s X f (d.μ i),fun i j=>send s X f (d.cube i j),
      fun i j _=>send s X f (d.sq i j),ha,hz,
      fun j _=>send s X f (d.gain (j+1)),fun j _=>send s X f (d.drift (j+1)),
      fun i _ j _=>send s X f (d.slope i j)⟩
  exact w.row (Nat.sub_le n 1)

abbrev Terms := List (ℕ × ℕ)

/-- Each pair holds the mixed-radix address and coefficient of a monomial. -/
def pack (s : Site) : Terms → Cell s
  | [] => 0
  | (k,r)::a => atom s k r + pack s a

def readAt (rad : List ℕ) (X : List K) : Terms → K
  | [] => 0
  | (k,r)::a => r*tag rad X k+readAt rad X a

theorem reads (s : Site) (X : List K) (p : Terms) :
    Sound X (pack s p) (readAt s.radix X p) := by
  induction p with
  | nil => exact zero s X
  | cons z m ih =>
    obtain ⟨j,v⟩:=z
    simp only [pack,readAt]
    exact ((mono s X j v).congr (by rw [Int.cast_natCast])).add ih

end LinePack
