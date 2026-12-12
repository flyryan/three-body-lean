module

public import ThreeBody.SevenClock

/-! # From a complete set of verified interval inequalities to an exact count -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven
abbrev Pair := ℕ × ℕ
def allowed (p : Pair) := p.1 < p.2 ∧ p.2 < 3
abbrev Distances := Pair → ℝ → ℝ

/-- The physical events being counted. -/
def Events (D : Distances) : Set (Pair × ℝ) :=
  {w | allowed w.1 ∧ w.2 ∈ Ioo 0 12 ∧ D w.1 w.2 < 3/5 ∧ IsLocalMin (D w.1) w.2}

def separation (D : Distances) (τ : ℝ → ℝ) (i : Fin 7) : ℝ → ℝ :=
  D (data i).pair ∘ τ

/-- A verified bracket and residual bounds for the distance and clock.
Providing the functions and proofs here is a separate numerical task. -/
structure Segment (D : Distances) (τ : ℝ → ℝ) (x L : ℝ) (i : Fin 7) where
  a : ℝ
  b : ℝ
  g : ℝ → ℝ
  k : ℝ → ℝ
  m : ℝ
  z : ℝ
  R : ℝ
  start : 0 ≤ a
  finish : b ≤ L
  test : Bracket (separation D τ i) g k a b m
  candidate : z ∈ Icc a b
  residue : |g z| ≤ R
  time : Approx (data i).time τ a b x z m R
  gap : Approx (data i).distance (separation D τ i) a b x z m R

/-- To use the theorem one must cover *all* pairs and the whole interval.
Every point below the cutoff in the time range must be ruled out by
a sign test or lie inside a corresponding segment. -/
structure Cover (D : Distances) (τ : ℝ → ℝ) (x L : ℝ) where
  clock : Clock τ L
  part : ∀ i, Segment D τ x L i
  screen : ∀ p, allowed p → ∀ s ∈ Ioo 0 L, τ s ∈ Ioo 0 12 → D p (τ s) < 3/5 →
    Excluded (D p ∘ τ) s ∨
      ∃ i, (data i).pair = p ∧ s ∈ Ioo (part i).a (part i).b

variable {D : Distances} {τ : ℝ → ℝ} {x L : ℝ} {i : Fin 7} {s : ℝ}

lemma Segment.interior (A : Segment D τ x L i) (hs : s ∈ Ioo A.a A.b) :
    s ∈ Ioo 0 L := ⟨A.start.trans_lt hs.1,hs.2.trans_le A.finish⟩

theorem Segment.bounds (A : Segment D τ x L i) (hs : s ∈ Ioo A.a A.b)
    (hm : IsLocalMin (separation D τ i) s) :
    (data i).time.encloses x (τ s) ∧
    (data i).distance.encloses x (D (data i).pair (τ s)) := by
  have he := A.test.residual hs hm A.candidate A.residue
  exact ⟨A.time.contains A.candidate (Ioo_subset_Icc_self hs) he,
    A.gap.contains A.candidate (Ioo_subset_Icc_self hs) he⟩

lemma allowed_entry (i : Fin 7) : allowed (data i).pair := by
  rw [(digits i).2.2.2.2]
  unfold allowed
  dsimp only
  omega

/-- A certificate implies that the rounded enclosures locate every
minimum of every pair below the distance threshold. -/
theorem Cover.exhaustive (C : Cover D τ x L) (hx : |x| ≤ 1) :
    ∃ t : Fin 7 → ℝ, StrictMono t ∧ Within x t (fun i => D (data i).pair (t i)) ∧
      Events D = range (fun i => ((data i).pair,t i)) := by
  choose s hs hu using fun i => (C.part i).test.one_minimum
  let t := fun i => τ (s i)
  let d := fun i => D (data i).pair (t i)
  have hh : Within x t d := fun i => (C.part i).bounds (hs i).1 (hs i).2
  obtain ⟨hb,ho,_⟩ := table hx hh
  refine ⟨t,ho,hh,?_⟩
  ext ⟨p,u⟩
  constructor
  · rintro ⟨hp,ht,hd,hm⟩
    obtain ⟨w,hw,hτ⟩ := C.clock.reaches ht
    change τ w = u at hτ
    subst u
    have hf := (C.clock.local_min hw).mpr hm
    rcases C.screen p hp w hw ht hd with he|⟨i,rfl,hi⟩
    · exact False.elim (he.no_minimum hf)
    have hw' := hu i w ⟨hi,hf⟩
    exact ⟨i,by rw [hw']⟩
  rintro ⟨i,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact ⟨allowed_entry i,(hb i).1,(hb i).2.1.2,
    (C.clock.local_min ((C.part i).interior (hs i).1)).mp (hs i).2⟩

/-- This is an implication. Its premise Cover has to be supplied for the
chosen trajectories before it gives an event count for Newton's equations. -/
theorem Cover.seven (C : Cover D τ x L) (hx : |x| ≤ 1) : (Events D).ncard = 7 := by
  obtain ⟨t,ho,_,he⟩ := C.exhaustive hx
  have hh : Function.Injective (fun i => ((data i).pair,t i)) :=
    fun _ _ h => ho.injective (congrArg Prod.snd h)
  rw [he,ncard_range_of_injective hh,Nat.card_fin]

end Seven

end ThreeBody
