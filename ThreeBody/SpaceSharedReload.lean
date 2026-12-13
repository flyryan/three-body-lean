module

public import ThreeBody.SpaceSharedBridge

/-! # The only new input at a reset is the exact rational normalization of its center -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

open Arithmetic
variable {p q : Point} {w : Array Point} {c : Circuit.Plan} {d₀ : Enclosures.Input}
  {C : Cache Point} {target tol : ℚ}

open Enclosures

def seedOf (P : Plan) (d₀ : Input) (h : ∀ i, Readable (d₀.seed i)) : Point :=
  ⟨input (fun i => approx (d₀.seed i) (h i) (terms P + 1))⟩

theorem seedOf_ok (P : Plan) (hd : Describes d₀ M e (width M e) I)
    (h : ∀ i, Readable (d₀.seed i)) :
    ‖I - (seedOf P d₀ h).real‖ ≤ noise P := by
  have h₀ (i : Coord) :
      |sample I i - ((output (seedOf P d₀ h).data i:ℚ):ℝ)| ≤ (Search.noise (terms P+1):ℝ) := by
    rw [seedOf,Circuit.output_input]
    exact (hd.seed i).accurate _ _
  refine (Point.error (Search.noise_pos _).le h₀).trans_eq ?_
  rw [noise,Search.noise,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,pow_succ]
  ring

def reload (d₀ : Input) (p : Point) : Input :=
  let v := p.normalize.data
  ⟨d₀.params,fun i => lit (output v i)⟩

lemma reload_ok (hd : Describes d₀ M e (width M e) I) (p : Point) :
    Describes (reload d₀ p) M e (width M e) (shrink p.real) := by
  rw [←p.normalize_eq]
  refine ⟨hd.params,fun i => ?_⟩
  rw [p.normalize.sample_eq]
  exact literal _

def takeTable (t : Table Ball) (m n : ℕ) : Array Point :=
  Array.ofFn fun k : Fin m => ⟨input (fun i => Enclosures.fraction n (t.entry k i).mid)⟩

lemma takeTable_eq (t : Table Ball) (m n : ℕ) (hk : k < m) (i : Coord) :
    output (getPoint (takeTable t m n) k).data i = Enclosures.fraction n (t.entry k i).mid := by
  simp only [getPoint,takeTable,Array.getElem?_ofFn,dite_eq_left hk,Option.getD_some,
    Circuit.output_input]

theorem read_table (hd : Describes d₀ M e (width M e) I) (p : Point) (n : ℕ)
    (h : precise (generate c (reload d₀ p) (terms P-1) n) (terms P) n (terms P+3) = true) :
    Precise P M e p.real
      (values (takeTable (generate c (reload d₀ p) (terms P-1) n) (terms P) n)) := by
  refine ⟨by simp only [values,takeTable,Array.size_map,Array.size_ofFn],?_⟩
  intro k hk
  rw [←real_get]
  apply le_trans (b := 2*(Search.noise (terms P+3):ℝ))
  · apply Point.error (Search.noise_pos _).le
    intro i
    rw [takeTable_eq _ _ _ hk]
    exact ((((reload_ok hd p).entry c (show k ≤ terms P-1 by omega) i).holds n).accurate
      (of_decide_eq_true h ⟨k,hk⟩ i))
  rw [noise,Search.noise,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,pow_add]
  exact le_of_eq (by ring)

end Shared
end Horizon

end ThreeBody.Space
