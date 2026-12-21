module

public import LineGram.Collapse
public import LineGram.Physical

@[expose] public section
namespace LineGram
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts Finset
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open EqualStep LineBasis
variable {F : Frame} {m : Col} {u v : ℝ}
local notation "X₀" => sites u v
local notation "M₀" => gravity m X₀
local notation "H₀" => pair m X₀

lemma from_chart (q : F.X=X₀) (h : Chart F m) : Balanced m u v 1 := by
  have x:=h.inward
  rw [q] at x
  intro i
  exact congrFun (x.trans (neg_one_smul ℝ _).symm) i

lemma live (a : 2<u) (b : u<v) (d : 2≤v-u) (np : ¬LineCensus.PairedOrder m)
    (q : F.X=X₀) (h : Chart F m) : LineVary.Live (F.params m) := by
  by_contra no
  have w:=thin h no
  have f:=from_chart q h
  obtain ⟨t,s,r,e,g⟩:=LineZero.two_roots h.pos a b f
  have all (y : ℝ) (z : admits m u v y) :
      bracket X₀ (shape 1 y) (H₀ (shape 1 y) (shape 1 y))=0 := by
    obtain ⟨k,i,j⟩:=LineZero.eigen z
    rw [←q] at j ⊢
    exact w.eigen h rfl j
  apply LineZero.no_second a b d h.pos np f e g r (all t e)
  obtain ⟨k,i,j⟩:=LineZero.eigen g
  have y:=LineZero.evaluate (k:=-1-k-tr M₀) rfl rfl f.grav j (by ring1)
  rw [all s g,mul_zero] at y
  linarith only [y]

theorem ordered (a : 2<u) (b : u<v) (d : 2≤v-u) (np : ¬LineCensus.PairedOrder m)
    (q : F.X=X₀) (h : Chart F m) : LinePairs.Admissible (F.params m) :=
  admissible h (q.symm ▸ LineOpen.increasing a b) (live a b d np q h)

lemma unpaired {l : ℝ} (p : l≠0) (n : ¬LineCensus.PairedOrder m) :
    ¬LineCensus.PairedOrder (l • m) := by
  rintro ⟨a,b⟩
  exact n ⟨mul_left_cancel₀ p a,mul_left_cancel₀ p b⟩

theorem ordered_list {p δ t l : ℝ}
    (a : 2<u) (b : u<v) (d : 2≤v-u) (np : ¬LineCensus.PairedOrder m)
    (q : F.X=X₀) (o : F.Y=p • F.X+shape δ t) (r : l≠0) (h : Chart F (l⁻¹ • m)) :
    ∃ B : Finset (ℝ × ℝ),B.card ≤ 18 ∧
      ∀ x g,Family m u v l x 0 δ t p g → scalesOf x l g ∈ B :=
  width_list q o r h (ordered a b d (unpaired (inv_ne_zero r) np) q h)

#print axioms ordered
#print axioms ordered_list

end

end LineGram
