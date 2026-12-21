module

public import LineRibbon.Eliminate
public import LineRibbon.Six
public import LineRibbon.Seven
public import LineRibbon.Eight
public import LineRibbon.Nine

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


variable {R : Type} [CommRing R]

def line (r : R) (v : ℕ→R) (c₀ c₁ c₂ c₃ c₄ c₅ : R) : Sample R where
  s := weigh r v 0 s7
  b := weigh r v 1 b7
  v := weigh r v 0 v8
  f := weigh r v 1 f8
  u := weigh r v 0 u8
  c₀ := c₀
  c₁ := c₁
  c₂ := c₂
  c₃ := c₃
  c₄ := c₄
  c₅ := c₅

def nine (r : R) (v : ℕ→R) :=
  line r v (weigh r v 0 a9) (weigh r v 1 b9) (weigh r v 2 c9)
    (weigh r v 0 d9) (weigh r v 1 e9) 0

lemma same_form {v y : ℕ→R} {r : R} {k : ℕ} {q : Form}
    (h : fits k q=true) (g : ∀ i∈smallKeys,13≤ i → v i=y i) :
    weigh r v k q=weigh r y k q := by
  induction q with
  | nil => rfl
  | cons x q ih =>
    rcases x with ⟨z,l⟩
    rw [fits,List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at h
    have f : ∀ i∈l,i∈smallKeys ∧ 13≤ i := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using h.1.2
    rw [weigh,weigh,ih h.2,List.map_congr_left (f:=v) (g:=y) (fun i e=>g i (f i e).1 (f i e).2)]

lemma nine_congr {v y : ℕ→R} {r : R} (g : ∀ i∈smallKeys,13≤ i → v i=y i) :
    nine r v=nine r y := by
  unfold nine line
  rw [same_form s7_ok g,same_form b7_ok g,same_form v8_ok g,same_form f8_ok g,
    same_form u8_ok g,same_form a9_ok g,same_form b9_ok g,same_form c9_ok g,
    same_form d9_ok g,same_form e9_ok g]

variable {s : Data} {x : Positions}

theorem projected (e : Entry s) (w : Law s x) (a : s.a≠0) (b : s.wide≠0)
    (r : ℝ) (g : r≠0) {v : ℕ→ℝ} (p : ∀ i∈smallKeys,13≤ i → lift s r i=v i) :
    (nine r v).short=0 := by
  rw [←nine_congr p]
  have y : r*(s.wide/r)=s.wide:=mul_div_cancel₀ _ g
  exact Sample.first _ (div_ne_zero b g) (a:=s.a^2) (w:=s.high)
    (use7 e w a b y) (use8 e w a b y) (use9 e w a b y)

end

end LineRibbon
