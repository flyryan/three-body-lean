module

public import LineFibre.Model

@[expose] public section
namespace LineFibre
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts EqualStep
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open Tilt Horizon Set Filter Topology Strait
variable {m : Col} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ u v ν σ p δ t l ω : ℝ}

open LineNormal LineCensus
local notation "M" => LineGuard.mass m

/-- A uniform bound for the two squared scales at each fixed projective shape. -/
def WidthCount (c : ℕ) : Prop :=
  ∀ {μ : Col} {u v l : ℝ}, 2<u → u<v → 2≤v-u → (∀ i,0<μ i) →
    ¬PairedOrder μ → Balanced μ u v l → ∀ e : ℝ×ℝ,
      ∃ S : Finset (ℝ×ℝ), S.card≤c ∧ Piece μ u v l e S

theorem sixteen : WidthCount 16 := fun a b d k n h e=>widths a b d k n h e

variable {c : ℕ}

/-- All motions for this word, with the shorter outside gap first. -/
theorem short (w : WidthCount c) (k : ∀ i,0<m i) (n : ¬PairedOrder m)
    (s : 2<u) (r : u<v) (d : 2≤v-u) (e : Balanced M u v l) :
    ∃ L : Finset PathPair,L.card≤3*c ∧ ∀ {I Q V₀ U B},
      LineZero.Turn m I Q V₀ U B → InOrder U u v → Covers L Q V₀ := by
  have pos:=LineBasis.scaled_pos k
  have np:=LineBasis.no_pair (k 0) n
  obtain ⟨R,j,f⟩:=LineZero.three s r d pos np e
  choose S card useS using w s r d pos np e
  let T (b : ℝ×ℝ):=(S b).image (read m u v l b)
  refine ⟨R.biUnion T,?_,?_⟩
  · calc
      _ ≤ ∑ b∈R,(T b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b∈R,c := Finset.sum_le_sum (fun b _=>Finset.card_image_le.trans (card b))
      _ = R.card*c := by simp
      _ ≤ 3*c := Nat.mul_le_mul_right _ j
  intro I Q V₀ U B a o
  obtain ⟨ν,x,y,z,σ,α,γ,hc,fr⟩:=LineZero.prepare a n o s r
  obtain ⟨_,_,rfl⟩:=LineBasis.unique_shape k s r e s r (fr.eq hc.inward)
  obtain ⟨p,δ,t,_,q⟩:=fr.pose
  have eq:=(q 1 one_ne_zero).eqn
  simp only [inv_one,one_mul] at eq
  have b:=LineBasis.portrait_family hc a.latePlane fr eq
  obtain ⟨cut,o⟩:=orient s r d n hc a.latePlane fr eq
  have mem : profile m (rate m ν σ) σ (LineZero.unit δ t) γ ∈ S (LineZero.point δ t) :=
    pass (useS _) cut o b
  refine ⟨_,Finset.mem_biUnion.mpr ⟨_,f _ _ _ _ _ b,Finset.mem_image_of_mem _ mem⟩,?_⟩
  exact follows a hc fr eq o (LineZero.unit_ne b.depth) (e.positive pos s r)

end

end LineFibre
