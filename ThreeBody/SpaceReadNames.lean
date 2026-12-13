module

public import ThreeBody.SpaceReadValue

/-! # Sharing the finite calculation among all coordinates of the new center -/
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

abbrev Sampler := ℕ → Point

def Computes (b : Sampler) (A : Sphere) : Prop :=
  ∀ n, ‖A - (b n).real‖ ≤ (Search.noise n:ℝ)

lemma Computes.each {b : Sampler} (H : Computes b A) (i : Coord) :
    Approximates (fun n => output (b n).data i) (sample A i) := by
  intro n
  have he := (sample_diff _ _ i).trans (H n)
  rwa [Point.sample_eq] at he

/-- Each delayed vector can be shared by any number of coordinate reads.
Above the finite stored range we compute at the requested precision. -/
@[noinline] def snapshots (b : Sampler) : Array (Thunk Point) :=
  Array.ofFn fun i : Fin 129 => Thunk.mk fun _ => b (i.val*32)

@[noinline] def fetch (b : Sampler) (a : Array (Thunk Point)) : Sampler :=
  fun n => if h : (n+31)/32 < a.size then a[(n+31)/32].get else b n

lemma Computes.fetch_ok {b : Sampler} (H : Computes b A) :
    Computes (fetch b (snapshots b)) A := by
  intro n
  dsimp only [fetch,snapshots]
  split
  · rw [Array.getElem_ofFn]
    exact (H (roundUp n)).trans (noise_down (roundUp_spec n).1)
  exact H n

/-- Only this proof is needed by the executable routine constructor. -/
def Consistent (b : Sampler) := ∃ A, Computes b A

def scalar (b : Sampler) (hb : Consistent b) (i : Coord) : Number :=
  routine (fun n => output (b n).data i) (by
    obtain ⟨A,h⟩ := hb
    exact ⟨_,h.each i⟩)

theorem scalar_ok {b : Sampler} (hb : Consistent b) (h : Computes b A) (i : Coord) :
    (scalar b hb i).val = sample A i :=
  routine_value (h.each i)

@[noinline] def nameRow (b : Sampler) (hb : Consistent b) : Row Number :=
  let a := snapshots b
  let g := fetch b a
  let hg : Consistent g := by
    obtain ⟨A,h⟩ := hb
    exact ⟨_,h.fetch_ok⟩
  input (scalar g hg)

theorem nameRow_ok {b : Sampler} (hb : Consistent b) (h : Computes b A) :
    RelRow Value (nameRow b hb) A := by
  unfold nameRow
  apply Tracks.input_spec
  intro i
  exact scalar_ok _ h.fetch_ok i

theorem computes (hd : Describes d M e (width M e) I) (hv : DiskData v (coeffs M e I))
    (h : Horizon.Shared.Ready c d) (hq : |q| < 1) :
    Computes (readPoint c d h q hq) (v q) :=
  readPoint_error hd hv h hq

theorem disk_sample (H : Run M e z)
    (hd : Describes d M e (width M e) (pack (z 0) 0)) (h : Horizon.Shared.Ready c d)
    (hq : |q| < 1) :
    Computes (readPoint c d h q hq) (diskPath M e z q) :=
  computes hd H.series h hq

theorem window_sample (H : Run M e z)
    (hd : Describes d M e (width M e) (globe M e z s)) (h : Horizon.Shared.Ready c d)
    (hq : |q| < 1) :
    Computes (readPoint c d h q hq) (refocus M e z s q) :=
  computes hd (H.window s) h hq

end Reading

end ThreeBody.Space
