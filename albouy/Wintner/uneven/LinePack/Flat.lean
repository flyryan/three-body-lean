module

public import LinePack.Result

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

structure Flat where
  slope : F
  pitch : F
  width : ℕ
  first : Quad
  second : Quad
  last : Quad

def pair {R : Type} [CommRing R] (f : Quad) (x z y : R) :=
  f.1*x+f.2.1*z+f.2.2*y

namespace Flat
set_option exponentiation.threshold 512

def data (h : Flat) := demo 0 h.slope h.pitch
def low (h : Flat) (n k : ℕ) (f : Quad) : Plan :=
  ⟨⟨2^376,[8,8]⟩,240,h.data,n,1,8,[],[(64,1)],k,
    [(2,f.1),(64,f.2.1),(16,f.2.2)]⟩
def seven (h : Flat) := h.low 7 25 h.first
def eight (h : Flat) := h.low 8 26 h.second
def nine (h : Flat) : Plan :=
  ⟨⟨2^384,[9]⟩,85,h.data,9,1,9,[],[(18,h.width)],28,
    [(4,h.last.1),(20,h.last.2.1),(36,h.last.2.2)]⟩
def check (h : Flat) := h.seven.check && h.eight.check && h.nine.check

variable {h : Flat}
open Bi (A E)

lemma seventh (g : h.seven.check=true) (Z : Bi K) :
    output ((h.data.map (prime K)).expand 0 Z) 7 =
      E^3*A^1 * pair h.first (A^2) Z (E^2) := by
  apply Plan.report g [A,E,Z]
  all_goals norm_num [seven,low,tag,readAt,pair]
  all_goals ring

lemma eighth (g : h.eight.check=true) (Z : Bi K) :
    output ((h.data.map (prime K)).expand 0 Z) 8 =
      E^3*A^2 * pair h.second (A^2) Z (E^2) := by
  apply Plan.report g [A,E,Z]
  all_goals norm_num [eight,low,tag,readAt,pair]
  all_goals ring

lemma ninth (g : h.nine.check=true) :
    output ((h.data.map (prime K)).expand 0 ((h.width:Bi K)*E^2)) 9 =
      E^3*A^1 * pair h.last (A^4) (A^2*E^2) (E^4) := by
  apply Plan.report g [A,E]
  all_goals norm_num [nine,tag,readAt,pair]
  all_goals ring

end Flat

end LinePack
