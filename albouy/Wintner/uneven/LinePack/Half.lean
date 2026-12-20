module

public import LinePack.Result

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

structure Half where
  slope : F
  pitch : Lin
  width : Quad
  pivot : ℕ
  line : Lin
  pivot' : ℕ
  row : Quad
  last : Cubic
  extra : Fourth

namespace Half
set_option exponentiation.threshold 512

def data (h : Half) := demo 34 h.slope 0
def six (h : Half) : Plan :=
  ⟨⟨2^300,[6,6,6]⟩,600,h.data,6,1,6,[(36,1)],[(216,1)],19,
    [(36,h.pivot),(1,h.line.1),(6,h.line.2)]⟩
def seven (h : Half) : Plan :=
  ⟨⟨2^320,[7,7]⟩,200,h.data,7,1,7,[(1,h.pitch.1),(7,h.pitch.2)],[(49,1)],22,
    [(49,h.pivot'),(2,h.row.1),(8,h.row.2.1),(14,h.row.2.2)]⟩
def high (h : Half) (n : ℕ) (v : Terms) : Plan :=
  ⟨⟨2^384,[9]⟩,85,h.data,n,1,9,[(1,h.pitch.1),(9,h.pitch.2)],
    [(2,h.width.1),(10,h.width.2.1),(18,h.width.2.2)],28,v⟩
def eight (h : Half) : Plan := h.high 8
  [(3,h.last.1),(11,h.last.2.1),(19,h.last.2.2.1),(27,h.last.2.2.2)]
def nine (h : Half) : Plan := h.high 9
  [(4,h.extra.1),(12,h.extra.2.1),(20,h.extra.2.2.1),(28,h.extra.2.2.2.1),(36,h.extra.2.2.2.2)]

def check (h : Half) := h.six.check && h.seven.check && h.eight.check && h.nine.check

variable {h : Half}
open Bi (A E)

lemma sixth (g : h.six.check=true) (U Z : Bi K) :
    output ((h.data.map (prime K)).expand U Z) 6 =
      E^3*A^1 * ((h.pivot:Bi K)*U+linear h.line A E) := by
  apply Plan.report g [A,E,U,Z]
  all_goals norm_num [six,tag,readAt,linear]
  ring

lemma seventh (g : h.seven.check=true) (Z : Bi K) :
    output ((h.data.map (prime K)).expand (linear h.pitch A E) Z) 7 =
      E^3*A^1 * ((h.pivot':Bi K)*Z+quadratic h.row A E) := by
  apply Plan.report g [A,E,Z]
  all_goals norm_num [seven,tag,readAt,linear,quadratic]
  all_goals ring

lemma eighth (g : h.eight.check=true) :
    output ((h.data.map (prime K)).expand (linear h.pitch A E) (quadratic h.width A E)) 8 =
      E^3*A^1 * cubic h.last A E := by
  apply Plan.report g [A,E]
  all_goals norm_num [eight,high,tag,readAt,linear,quadratic,cubic]
  all_goals ring

lemma ninth (g : h.nine.check=true) :
    output ((h.data.map (prime K)).expand (linear h.pitch A E) (quadratic h.width A E)) 9 =
      E^3*A^1 * fourth h.extra A E := by
  apply Plan.report g [A,E]
  all_goals norm_num [nine,high,tag,readAt,linear,quadratic,fourth]
  all_goals ring
end Half

end LinePack
