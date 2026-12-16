module

public import ThreeBody.SpatialTripleLimitClock

/-! # How a positive inertia or diameter floor would bound the encoded velocity -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release hiding gap
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

variable {d p : ℝ}

def nearTime (G : ℝ) (n : ℕ) := Ioo (date G-gap n) (date G)
def index (n : ℕ) := 2*n+11

lemma index_primrec : Primrec index :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    (Primrec.const 11)

lemma small_scale (n : ℕ) :
    gap (index n) = gap (n+3)^2/32 ∧ gap (n+3)=gap n/8 ∧ gap n≤1 := by
  have hh : gap (n+3)=gap n/8 := by unfold gap;rw [pow_add];ring
  refine ⟨?_,hh,pow_le_one₀ (by norm_num) (by norm_num)⟩
  rw [hh,index,gap,pow_add,show 2*n=n*2 by omega,pow_mul,gap]
  ring

theorem miss (h : Range G) (H : Launch G h.pos c D f)
    (hv : Names.value c≤gap (index n)) :
    ∃ t∈nearTime G n, t∈Ioo (0:ℝ) 1 ∧ Icc 0 t ⊆ D ∧
      (∀ u∈Icc 0 t, Sundman.ordinary (f u)) ∧
      diameter (f t)<gap n ∧ (masses G h.pos).spread (f t)<gap n := by
  have hx : 0≤Names.value c := by
    rcases Names.dyadic c with e|⟨b,e⟩
    · exact e.ge
    rw [e]
    exact (gap_pos _).le
  obtain ⟨ha,hb,hc⟩ := small_scale n
  have hp := gap_pos n
  have hp' := gap_pos (n+3)
  have hl : gap (n+3)<1 := by linarith only [hb,hc]
  have hw : |Names.value c|≤gap (n+3)^2/32 := by rwa [abs_of_nonneg hx,←ha]
  obtain ⟨t,ht,hr,hi,he,hq⟩ := (shot_nearby h hp' hl hw H).approach hp' hl le_rfl
  obtain ⟨hu,hi'⟩ := hq.size hp' h.pos
  have hz := (h.locate ht hr).short
  refine ⟨t,⟨by linarith only [hz,hp,hb],ht.2⟩,⟨ht.1,ht.2.trans (bounds h.pos h.high).2⟩,
    hi,he,hu.2.trans_lt (by linarith only [hb,hp]),hi'.2.trans_lt ?_⟩
  rw [hb]
  nlinarith only [hp,mul_le_of_le_one_right hp.le hc]

def Reserve (G : ℝ) (hg : 0<G) (c : Code) (n : ℕ) : Prop :=
  ∃ D f, Launch G hg c D f ∧ ∀ t∈nearTime G n, t∈Ioo (0:ℝ) 1 → t∈D →
    gap n≤diameter (f t) ∨ gap n≤(masses G hg).spread (f t)

/-- Even a guarantee restricted to an arbitrarily small left neighborhood
would work as an upper bound for a halting computation. -/
theorem reserve_forces (h : Range G) (hr : Reserve G h.pos c n) :
    gap (index n)<Names.value c := by
  obtain ⟨D,f,H,hh⟩ := hr
  apply lt_of_not_ge
  intro he
  obtain ⟨t,ht,hi,hj,_,ha,hb⟩ := miss h H he
  exact (hh t ht hi (hj (right_mem_Icc.mpr hi.1.le))).elim ha.not_ge hb.not_ge

theorem no_reserve (h : Range G) :
    ¬∃ b : Code → ℕ, Computable b ∧ ∀ c, Future G h.pos c → Reserve G h.pos c (b c) := by
  rintro ⟨b,hb,hp⟩
  exact Names.no_modulus ⟨fun c => index (b c),index_primrec.to_comp.comp hb,
    fun c hc => reserve_forces h (hp c ((future_iff h.pos h.high c).mpr hc))⟩

end TripleLimit
end ThreeBody.Space
