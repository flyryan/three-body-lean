module

public import ThreeBody.SpaceNewtonRadixOrbit

/-! # A checked itinerary for the 36, 77, 85 triangle released at rest -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton.Pythagoras
open Search Radix

variable {F : ℝ → Triple3} {D : Set ℝ} {Q V : Triple3}

/-- Exact unscaled initial data. The distances opposite the three bodies are
36, 77 and 85, respectively. -/
def system : Masses := ⟨36,77,85,1,by norm_num,by norm_num,by norm_num,by norm_num⟩

def model : Law := ⟨36,77,85⟩

lemma model_ok : model.Matches system := by
  norm_num [model,Law.Matches,system]

/-- Two times the independent coordinate radius absorbs the factor √3. -/
def uncertainty : ℚ := 2/(2:ℚ)^152

def firstBox : Box := ⟨0,
  (![-85/2,0,0],![85/2,0,0],![4633/170,2772/85,0]),
  (0,0,0),uncertainty,uncertainty⟩

def finalBox : Box := ⟨67,
  (![5440551/100000,4693445/100000,0],![1417660/100000,20695/100000,0],
    ![1186827/100000,1254617/100000,0]),
  (![287789/100000,284841/100000,0],![-77634/100000,-34605/100000,0],
    ![-51560/100000,-89291/100000,0]),1/10000,1/10000⟩

def edge (a b : Box) (g : Tile) : Bool :=
  g.check model (1/1000) a && Burrau.fits (g.after a) b

/-- Only constructors are a checked step or concatenation at the same box.
In particular a list of unchecked samples cannot be inserted into this proof. -/
inductive Route : Box → Box → Prop where
  | step {a b : Box} (g : Tile) (h : edge a b g = true) : Route a b
  | join {a b c : Box} : Route a b → Route b c → Route a c

lemma edge_time {a b : Box} {g : Tile} (he : edge a b g = true) :
    a.time + g.span = b.time := by
  obtain ⟨_,hh⟩ := Bool.and_eq_true _ _ |>.mp he
  exact (of_decide_eq_true hh).1

variable {a₀ a₁ : Box}

theorem Route.flight (hb : Route a₀ a₁)
    (H : MaximalFlight system Q V D F) (ha : At a₀ D F) :
    At a₁ D F ∧ ∀ t ∈ Icc (a₀.time:ℝ) (a₁.time:ℝ), t ∈ D ∧ Apart (F t) (1/1000) := by
  induction hb with
  | @step a b g he =>
    obtain ⟨hc,hf⟩ := (Bool.and_eq_true _ _).mp he
    have hg := Tile.paid_of_check hc
    have hd : (0:ℚ) < 1/1000 := by norm_num
    refine ⟨Burrau.fits_ok (hg.next hd model_ok H ha) hf,?_⟩
    have ht : (g.after a).time = b.time := edge_time he
    rw [←ht]
    intro t hu
    have hx := hg.course hd model_ok H ha hu
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hx
  | @join a b c _ _ ih₁ ih₂ =>
    obtain ⟨h₁,f₁⟩ := ih₁ ha
    obtain ⟨h₂,f₂⟩ := ih₂ h₁
    refine ⟨h₂,?_⟩
    intro t ht
    rcases le_total t (b.time:ℝ) with h|h
    · exact f₁ t ⟨ht.1,h⟩
    exact f₂ t ⟨h,ht.2⟩

end Newton.Pythagoras

end ThreeBody.Space
