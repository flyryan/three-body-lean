module

public import ThreeBody.SpaceLocalTrace
public import ThreeBody.SpatialInputProgram

/-! # Converting the physical enclosure streams to finite dyadic step data -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

open ThreeBody.Release
open Enclosures hiding Point
variable {d : Input} {p : Params Cell} {i : Row Cell} {f : ℝ → Phase}
  {c : Circuit.Plan} {vs : List Choice} {ys : Path} {v : Answer}
  {X : Sphere} {T : ℝ} {ε y₂ y₃ : ℚ} {u : Target}

def load (k : ℕ) (v : Name) : Cell :=
  let b := v k
  ⟨b.mid,b.rad.natAbs⟩

lemma unit_gap (k : ℕ) : unit k * gap k = 1 := by
  simpa only [unit,den,Int.cast_pow,Int.cast_ofNat] using den_gap k

lemma load_ok {v : Name} (hv : Rep v x) (k : ℕ) : Member k (load k v) x := by
  have h := mul_le_mul_of_nonneg_left (hv.holds k) (unit_pos k).le
  simp only [Enclosures.read] at h
  have he (j : ℤ) : unit k * (j * gap k) = j := by
    rw [mul_left_comm,unit_gap,mul_one]
  have hn : unit k * |x - (v k).mid * gap k| = |unit k * x - (v k).mid| := by
    rw [←show unit k * (x - ↑(v k).mid * gap k) = unit k * x - ↑(v k).mid from
      by rw [mul_sub,he],abs_mul,abs_of_pos (unit_pos _)]
  rw [hn,he] at h
  dsimp only [Member,load]
  rw [cast_abs]
  exact h.trans (le_abs_self _)

def loadParams (k : ℕ) (d : Input) : Params Cell := mapParams (load k) d.params

def loadRow (k : ℕ) (d : Input) : Row Cell := input (load k ∘ d.seed)

lemma params_ok (hd : Describes d M e t X) (k : ℕ) :
    Represents (Member k) (loadParams k d) M e t :=
  ⟨load_ok hd.params.inv₁ _,load_ok hd.params.inv₂ _,load_ok hd.params.inv₃ _,
    load_ok hd.params.c₁ _,load_ok hd.params.c₂ _,load_ok hd.params.c₃ _,
    load_ok hd.params.energy _,load_ok hd.params.delta _⟩

lemma row_ok (hd : Describes d M e t X) (k : ℕ) :
    Tracks (Member k) (output (loadRow k d)) X := by
  intro j
  rw [loadRow,Circuit.output_input]
  exact load_ok (hd.seed j) _

def requestTime (k : ℕ) (t : Number) : Target :=
  let a := t.data k
  ⟨Enclosures.fraction k a.mid,Enclosures.fraction k a.rad⟩

lemma request_ok (k : ℕ) (t : Number) : (requestTime k t).Covers t.val := by
  simp only [Target.Covers,requestTime,fraction_read]
  exact t.rep.holds k

def build (c : Circuit.Plan) (k : ℕ) (d : Input) (vs : List Choice) :=
  trace c k (loadParams k d) (loadRow k d) vs

theorem build_ok (H : Run M e f) (hd : Describes d M e t (globe M e f s))
    (hb : build c k d vs = some ys) :
    ys.Valid M e f k ∧ ys.segments.length = vs.length ∧
    Tracks (Member k) (output ys.finish) (globe M e f (s+duration vs)) :=
  trace_ok H (params_ok hd k) (row_ok hd k) hb

theorem from_zero (H : Run M e f) (hd : Describes d M e t (pack (f 0) 0))
    (hb : build c k d vs = some ys) :
    ys.Valid M e f k ∧ ys.segments.length = vs.length ∧
    Tracks (Member k) (output ys.finish) (globe M e f (duration vs)) := by
  rw [← H.globe_zero] at hd
  simpa only [zero_add] using build_ok H hd hb

end Local

end ThreeBody.Space
