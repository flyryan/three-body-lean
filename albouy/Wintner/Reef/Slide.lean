module

public import Reef.Antiderivative
public import Reef.Shore
public import Reef.Enlarge

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

def Slide (z : ps) : Graph := fun f a => ∀ c, Pulse z f c → Drift c a

variable {b : ℂ} {A R : Graph} {f t z : ps} {a y w : TT} {v c : ℝ}

lemma Drift.swap (u : Drift c a) (e : Same y a) : Drift c y := by
  intro r
  filter_upwards [u r,e r,e 0] with x i j k
  rw [j,k,i]

lemma Drift.combine {w' : ℝ} (i : Drift (c+ -v*w') a) (d : Drift w' y) :
    Drift c (a+real v*y) := by
  intro r
  filter_upwards [i r,d r] with x e k
  simp only [Pi.add_apply,Pi.mul_apply,real]
  rw [e,k,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

lemma Shore.slide (j : Shore b A) (h : Atom z) (l : z≠0) : A ≤ Slide z := by
  intro f a e c i
  rw [j.vanish h l i ⟨_,e⟩]
  intro r
  filter_upwards [j.steady e r] with x q
  simp [q]

lemma add_slide (u : Tape b R) (d : New R t) (s : R ≤ Slide z) (i : Pulse z t v)
    (tape : Tape b (Extend R t y)) (j : Drift v y)
    (h : ∀ {g c}, Pulse z g c → Dom R (δ g)) :
    Extend R t y ≤ Slide z := by
  rintro f a ⟨n,m⟩ c p
  obtain ⟨r,k,e⟩ := d.low u m.budget (h p)
  have q := p.add (i.scale (-r))
  rw [map_neg,neg_mul,←sub_eq_add_neg] at q
  have e' := tape.add (Extend.le R t y _ _ e)
    (tape.mul (tape.lit r) (Extend.elt u t y))
  rw [sub_add_cancel] at e'
  exact ((s _ _ e _ q).combine j).swap (tape.unique ⟨_,m⟩ e')

lemma translate (b : ℂ) (h : Atom z) (l : z≠0) :
    ∃ R, Tape b R ∧ R ≤ Slide z ∧ (∀ f,Stack f → ∃ a,R f a ∧ Static a) ∧
      ∀ f c, Pulse z f c → Dom R f := by
  obtain ⟨A,d⟩ := shore b
  obtain ⟨R,e,u,s,w⟩ := d.toTape.max _ (d.slide h l)
  have p : ∀ {g c}, Pulse z g c → Dom R (δ g) := fun i => (d.pulse h l i).mono e
  refine ⟨R,u,s,fun _ k => (d.body k).imp fun _ q => ⟨e _ _ q,d.steady q⟩,?_⟩
  intro t r i
  by_contra o
  have n : New R t := ⟨p i,o⟩
  obtain ⟨a,v⟩ := d.pulse h l i
  obtain ⟨y,j,q⟩ := d.toTape.shift v (d.steady v) r
  have b' := Extend.tape u n (e _ _ v) j
  exact o ⟨_, w _ b' (add_slide u n s i b' q p) (Extend.le _ _ _) _ _ (Extend.elt u _ _)⟩

end Reef
