module

public import ThreeBody.SpaceNewtonEventSign

/-! # Exclusion tests also cover joints of successive intervals -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

def distant (b : Track) :=
  decide (((b.scale:ℚ)*(3/5+b.dq))^2 ≤ (low (squareZ b.q):ℚ))

def signed (b : Track) : Bool :=
  let q := b.prodZ
  let e := b.productError
  decide (e < floorZ b q ∨ e < floorZ b (opposite q))

/-- Successful tests rule out a local minimum below 3/5, including at
either endpoint. A rising product can also have both signs outside the
interval, so endpoint comparisons avoid a further subdivision. -/
def emptyTrack (b : Track) : Bool :=
  distant b || signed b || (rising b && (posTest b 0 || negTest b 1))

variable (hC : Tracking b U V₀ A₀)
include hC

lemma Tracking.nonzero (hs : signed b = true) (hx : x ∈ Icc (0:ℝ) 1) :
    radialPair U V₀ x ≠ 0 := by
  have h := hC.product hx
  rcases of_decide_eq_true hs with h₁ | h₂
  · have he : (b.productError:ℝ) < floorZ b b.prodZ := by exact_mod_cast h₁
    exact ne_of_gt (by linarith only [he.trans_le (floorZ_ok _ _ hx),(abs_le.mp h).1])
  have he : (b.productError:ℝ) < floorZ b (opposite b.prodZ) := by exact_mod_cast h₂
  have hu := he.trans_le (floorZ_ok _ _ hx)
  rw [opposite_ev,neg_div] at hu
  exact ne_of_lt (by linarith only [hu,(abs_le.mp h).2])

theorem Tracking.none (he : emptyTrack b = true) (hx : x ∈ Icc (0:ℝ) 1) :
    ¬LocalVisit U x := by
  intro ha
  have hz := hC.toPairLaw.zero hx ha.2
  simp only [emptyTrack,Bool.or_eq_true,Bool.and_eq_true] at he
  rcases he with (hd|hs)|⟨hr,ht⟩
  · exact (hC.far hx (of_decide_eq_true hd)).not_gt ha.1
  · exact hC.nonzero hs hx hz
  have hm := (hC.ascends hr).monotoneOn
  rcases ht with h₀|h₁
  · have hp := hC.pos_at (by norm_num) h₀
    rw [Rat.cast_zero] at hp
    exact (lt_irrefl _) ((hp.trans_le (hm (left_mem_Icc.mpr zero_le_one) hx hx.1)).trans_eq hz)
  have hp := hC.neg_at (by norm_num) h₁
  rw [Rat.cast_one] at hp
  exact (lt_irrefl _) (hz.symm.trans_lt ((hm hx (right_mem_Icc.mpr zero_le_one) hx.2).trans_lt hp))

/-- A bracketing sign change and strict increase give a genuine local
minimum and exclude any other local minimum on the closed panel. -/
theorem Tracking.uniqueness (hr : rising b = true)
    (hl : 0 < (lo:ℝ)) (ho : (lo:ℝ) < hi) (hu : (hi:ℝ) < 1)
    (hn : negTest b lo = true) (hp : posTest b hi = true) :
    ∃ c ∈ Ioo (lo:ℝ) (hi:ℝ), IsLocalMin (fun x => ‖U x‖) c ∧
      ∀ x ∈ Icc (0:ℝ) 1, IsLocalMin (fun y => ‖U y‖) x → x = c := by
  have hL := hC.neg_at ⟨hl.le,(ho.trans hu).le⟩ hn
  have hR := hC.pos_at ⟨(hl.trans ho).le,hu.le⟩ hp
  have hs : Icc (lo:ℝ) (hi:ℝ) ⊆ Icc 0 1 := Icc_subset_Icc hl.le hu.le
  obtain ⟨c,hc,hz⟩ := intermediate_value_Icc ho.le (hC.toPairLaw.cont.mono hs)
    (show (0:ℝ) ∈ Icc _ _ from ⟨hL.le,hR.le⟩)
  have hi₀ : c ∈ Ioo (lo:ℝ) (hi:ℝ) := by
    refine ⟨lt_of_le_of_ne hc.1 ?_,lt_of_le_of_ne hc.2 ?_⟩
    · intro he
      rw [←he] at hz
      exact hL.ne hz
    intro he
    rw [he] at hz
    exact hR.ne' hz
  have hm := hC.ascends hr
  exact ⟨c,hi₀,hC.toPairLaw.smallest hm ⟨hl.trans hi₀.1,hi₀.2.trans hu⟩ hz,
    fun _ hx ht => hm.injOn hx (hs hc) ((hC.toPairLaw.zero hx ht).trans hz.symm)⟩

end Newton

end ThreeBody.Space
