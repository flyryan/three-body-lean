module

public import ThreeBody.SpaceReadTrial

/-! # Reusing a fine physical input enclosure at coarser precisions -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

/-- At a coarser precision for which the stored interval suffices, round
its midpoint once. All other reads revert to the original name. -/
@[noinline] def cached (v : Name) (n : ℕ) (a : Ball) : Name :=
  fun k => if k < n ∧ fine n k a = true then
    ⟨(Enclosures.point k (Enclosures.fraction n a.mid)).mid,2⟩ else v k

theorem cached_rep {v : Name} {x : ℝ} (hv : Rep v x) (n : ℕ) :
    Rep (cached v n (v n)) x := by
  constructor
  · intro k
    unfold cached
    split
    next hf =>
      let y := Enclosures.fraction n (v n).mid
      have he : (Search.noise k:ℝ) = gap k := by simp [gap,Search.noise]
      have hi : |(y:ℝ) - read k (Enclosures.point k y).mid| ≤ gap k := by
        simpa only [Holds,Enclosures.point,read_one] using point_ok k y
      have ha := (abs_sub_le x (y:ℝ) _).trans (add_le_add ((hv.holds n).accurate hf.2) hi)
      rw [he,←two_mul] at ha
      change |x - read k (Enclosures.point k y).mid| ≤ read k 2
      simpa only [Enclosures.read,Int.cast_ofNat] using ha
    exact hv.holds k
  apply hv.small.congr'
  filter_upwards [eventually_ge_atTop n] with k hk
  simp [cached,not_lt.mpr hk]

@[noinline] def prime (n : ℕ) (p : Number) : Number :=
  let a := p.data n
  ⟨cached p.data n a,by
    obtain ⟨x,hx⟩ := p.valid
    exact ⟨x,cached_rep hx n⟩⟩

@[simp] lemma prime_val (n : ℕ) (p : Number) : (prime n p).val = p.val :=
  Number.val_eq (cached_rep p.rep n)

def primeTrio (n : ℕ) (u : Trio) :=
  (mapTri (prime n) u.1,mapTri (prime n) u.2.1,mapTri (prime n) u.2.2)

@[simp] theorem prime_points (n : ℕ) (p : Trio) :
    points (primeTrio n p) = points p := by
  simp only [points,primeTrio,mapTri,vec,prime_val]

@[noinline] def primeRow (n : ℕ) (a : Cartesian) : Cartesian :=
  ⟨primeTrio n a.x,primeTrio n a.v,prime n a.time⟩

variable {sys : Enclosures.System} {a : Cartesian} {ε : ℚ} {b : Search.Box} {y : Result}

theorem prime_ordinary (n : ℕ) (h : Ordinary a.x) : Ordinary (primeRow n a).x := by
  simpa only [Ordinary,primeRow,prime_points] using h

theorem Matches.prime (ha : Matches a M e z t) (n : ℕ) :
    Matches (primeRow n a) M e z t := by
  simpa only [Matches,Ordinary,primeRow,prime_points,prime_val] using ha

/-- The same starting values and target time suffice. This wrapper also
shares the chosen scalar precision with the frame restoration and chart
selection, which can request many lower precisions. -/
def aim (c : Circuit.Plan) (sys : Enclosures.System) (a : Cartesian) (h : Ordinary a.x)
    (ε : ℚ) (b : Search.Box) (depth n : ℕ) : Option Result :=
  trial c sys (primeRow n a) (prime_ordinary n h) ε b depth n

theorem aim_ok {D : Set ℝ} {f : ℝ → Triple3} {h : Ordinary a.x}
    (H : MaximalFlight sys.physical (points a.x) (points a.v) D f)
    (he : 0 < ε) (hy : aim c sys a h ε b j n = some y) :
    y.Correct ε a.time.val D f := by
  have hh : MaximalFlight sys.physical (points (primeRow n a).x)
      (points (primeRow n a).v) D f := by simpa only [primeRow,prime_points]
  simpa only [primeRow,prime_val] using trial_ok hh he hy

theorem aim_reaches {h : Ordinary a.x} (ha : Matches a sys.physical e z t)
    (H : Run sys.physical e z) (hall : lifetime sys.physical e z = univ)
    (he : 0 < ε) (hy : aim c sys a h ε b j n = some y) :
    Reaches sys.physical (z 0) ε y :=
  ha.reaches H (aim_ok (ha.maximal H hall) he hy)

end Reading

end ThreeBody.Space
