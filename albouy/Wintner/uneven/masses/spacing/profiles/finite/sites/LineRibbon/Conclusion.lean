module

public import LineRibbon.Project
public import LineRibbon.Ten

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


variable {R : Type} [CommRing R]

def ten (r : R) (v : ℕ→R) :=
  line r v (weigh r v 0 a10) (weigh r v 1 b10) (weigh r v 2 c10)
    (weigh r v 0 d10) (weigh r v 1 e10) (weigh r v 0 f10)

lemma ten_congr {v y : ℕ→R} {r : R} (g : ∀ i∈smallKeys,13≤ i → v i=y i) :
    ten r v=ten r y := by
  unfold ten line
  rw [same_form s7_ok g,same_form b7_ok g,same_form v8_ok g,same_form f8_ok g,
    same_form u8_ok g,same_form a10_ok g,same_form b10_ok g,same_form c10_ok g,
    same_form d10_ok g,same_form e10_ok g,same_form f10_ok g]

def scaled (r : R) (m : Table R) : Table R :=
  fun i j c=>if 3≤ i+j then r*m i j c else m i j c

variable {s : Data} {x : Positions}

lemma extend_lift {r : ℝ} {i : ℕ} (q : i∈smallKeys) (u : 13≤ i) :
    lift s r i=fetch s.rate (scaled r (direct s)) i := by
  simp only [smallKeys,List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | omega

/-- Scales can be eliminated even if a leading coefficient at order
seven or eight is zero. Only the actual clock and transverse scale must
be nonzero. A free common factor r in the high moments is allowed. -/
theorem eliminate (e : Entry s) (w : Law s x) (a : s.a≠0) (b : s.wide≠0)
    (r : ℝ) (g : r≠0) :
    let v:=fetch s.rate (scaled r (direct s))
    (nine r v).short=0 ∧ (ten r v).long=0 := by
  dsimp only
  have p : ∀ i∈smallKeys,13≤ i → lift s r i=fetch s.rate (scaled r (direct s)) i :=
    fun _ q h=>extend_lift q h
  refine ⟨projected e w a b r g p,?_⟩
  rw [←ten_congr p]
  have y : r*(s.wide/r)=s.wide:=mul_div_cancel₀ _ g
  exact Sample.second _ (div_ne_zero b g) (a:=s.a^2) (w:=s.high)
    (use7 e w a b y) (use8 e w a b y) (use10 e w a b y)

end

end LineRibbon
