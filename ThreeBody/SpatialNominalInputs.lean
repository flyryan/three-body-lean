module

public import ThreeBody.SpaceNewtonEventCensus
public import ThreeBody.SevenTable

/-! # Proposed brackets at the original velocities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Nominal

/-- Narrow rational intervals to test against Newton's equations. -/
def entry (p : Pair) (t d : ℕ) : Report :=
  ⟨p, ((t:ℚ)-1)/10^34, ((t:ℚ)+1)/10^34, ((d:ℚ)-1000)/10^33, ((d:ℚ)+1000)/10^33⟩

def proposed : Fin 7 → Report :=
  ![entry .bc 18793479157623699509676690085783095 9704654227284320917029189331574,
    entry .ac 30242151356789189418428649569151349 571448962833165672489646961147148,
    entry .bc 38005114680355381113174833104809247 61151195567859599173792700300535,
    entry .ac 68976986243722437300905175355906121 103244195385502552906562796682856,
    entry .bc 87597724151400686433512350637148294 8528457156564882951576588003158,
    entry .ac 99628266785642865387128391464299874 461677399588835070723443874547110,
    entry .bc 116118522560874343275726572437781208 165601587256027476827157411275688]

def list : List Report := List.ofFn proposed

lemma size : list.length = 7 := List.length_ofFn

lemma label : ∀ i, (proposed i).label = if i.val % 2 = 0 then .bc else .ac := by
  decide +kernel

/-- The physical check and the complete event count both have to pass. -/
def test (gs : List Panel) : Option Box :=
  if count (origin (Enclosures.TestFlight.problem 1)) gs list then twelve gs else none

theorem accepted {gs : List Panel} {b : Box} (h : test gs = some b) :
    twelve gs = some b ∧ count (origin (Enclosures.TestFlight.problem 1)) gs list = true := by
  unfold test at h
  split at h
  · exact ⟨h,by assumption⟩
  contradiction

end Newton.Nominal

end ThreeBody.Space
