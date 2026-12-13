module

public import ThreeBody.SpaceLocalFind

/-! # Composing arbitrarily many certified local steps -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

open Horizon.Shared (Point)
variable {C : Config} {a : Jet} {b : Row Jet} {p : Params Cell} {L l h q ε : ℚ}
  {f : ℝ → Phase} {A : Sphere} {T : ℝ}

variable {u : Target} {y₂ y₃ : ℚ} {w : Point} {i : Row Cell}

/-- A solved segment and the enclosure with which the next segment starts. -/
structure Path where
  segments : List Segment
  finish : Row Cell

def compile (c : Circuit.Plan) (k : ℕ) (p : Params Cell) (i : Row Cell) (v : Choice) :
    Option Segment :=
  let C := v.config k
  (attempt c C p i v.length).map (fun b => ⟨C,v.length,b⟩)

def trace (c : Circuit.Plan) (k : ℕ) (p : Params Cell) :
    Row Cell → List Choice → Option Path
  | a, [] => some ⟨[],a⟩
  | a, v::vs => do
    let g ← compile c k p a v
    let ys ← trace c k p (endpoint g.cfg g.row) vs
    return ⟨g::ys.segments,ys.finish⟩

def duration : List Choice → ℚ
  | [] => 0
  | v::vs => v.length + duration vs

def Path.Valid (ys : Path) (M : Masses) (e : ℝ) (f : ℝ → Phase) (k : ℕ) :=
  ∀ g ∈ ys.segments, g.Valid M e f k

variable {c : Circuit.Plan} {v : Choice} {g : Segment} {vs : List Choice} {ys : Path}

theorem compile_ok (H : Run M e f) (hp : Represents (Member k) p M e t)
    (hi : Tracks (Member k) (output i) (globe M e f s))
    (hc : compile c k p i v = some g) :
    g.Valid M e f k ∧
    Tracks (Member k) (output (endpoint g.cfg g.row)) (globe M e f (s+v.length)) := by
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hc
  have he := attempt_ok hw
  exact ⟨⟨rfl,s,encloses H hp hi he⟩,valid_end H.globe_deriv hp hi he⟩

theorem trace_ok (H : Run M e f) (hp : Represents (Member k) p M e t)
    (hi : Tracks (Member k) (output i) (globe M e f s))
    (hc : trace c k p i vs = some ys) :
    ys.Valid M e f k ∧ ys.segments.length = vs.length ∧
    Tracks (Member k) (output ys.finish) (globe M e f (s+duration vs)) := by
  induction vs generalizing i s ys with
  | nil =>
    simp only [trace,Option.some.injEq] at hc
    subst ys
    refine ⟨fun _ h => False.elim (List.not_mem_nil h),rfl,?_⟩
    simpa [duration]
  | cons v vs ih =>
    rw [trace] at hc
    obtain ⟨g,hg,hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨zs,hz,hr⟩ := Option.bind_eq_some_iff.mp hc
    change some _ = some _ at hr
    cases hr
    obtain ⟨hg',ha⟩ := compile_ok H hp hi hg
    obtain ⟨h₁,h₂,h₃⟩ := ih ha hz
    refine ⟨?_,by simp [h₂],?_⟩
    · intro g' hg''
      rcases List.mem_cons.mp hg'' with rfl|hh
      · exact hg'
      exact h₁ _ hh
    rw [duration,Rat.cast_add,←add_assoc]
    exact h₃

def find : List Segment → Target → ℚ → ℕ → Option Answer
  | [],_,_,_ => none
  | g::rest,u,ε,n => (query g u ε n).orElse (fun _ => find rest u ε n)

theorem find_ok {gs : List Segment} {a : Answer} (H : Run M e f)
    (hv : ∀ g ∈ gs, g.Valid M e f k) (hu : u.Covers T)
    (hw : Search.FractionsAt M k y₂ y₃)
    (hy : find gs u ε n = some a) : Good a M e f T ε y₂ y₃ := by
  induction gs with
  | nil => cases hy
  | cons g gs ih =>
    rw [find] at hy
    cases he : query g u ε n with
    | none =>
      rw [he] at hy
      exact ih (fun j hj => hv _ (List.mem_cons_of_mem _ hj)) hy
    | some v =>
      rw [he] at hy
      cases hy
      exact query_ok H (hv g List.mem_cons_self) hu hw he

end Local

end ThreeBody.Space
