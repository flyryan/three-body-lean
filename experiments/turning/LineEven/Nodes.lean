module

public import LinePivot.Choose
public import LinePivot.Symmetry
public import LineSite.Volume

@[expose] public section
namespace LineEven
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard
open LineSite (K31 Falls At4 zeroAt)

/-- The residue assumptions refer only to the two variable sites. -/
structure Near (A : ValuationSubring ℝ) [CharP (FieldAt A) 31] (G : Frame) : Prop where
  x : Falls A G.u 4
  y : Falls A G.v 6

def Chart (G : Frame) :=
  ∃ (A : ValuationSubring ℝ) (p : CharP (FieldAt A) 31), @Near A p G

theorem exact_sites : Chart ⟨4,6,by norm_num,by norm_num⟩ := by
  obtain ⟨A,c⟩:=zeroAt
  exact ⟨A,c,.nat 4,.nat 6⟩

def nodes : List4 K31 := sites 4 6
def gap (i j : Label) := if i < j then nodes j-nodes i else nodes i-nodes j
def cube (i j : Label) := (gap i j)⁻¹^3
def sq (i j : Label) := ((nodes j-nodes i)^2)⁻¹

lemma apart (i j : Label) (d : i≠j) : nodes j-nodes i≠0 :=
  (show ∀ i j:Label,i≠j → nodes j-nodes i≠0 by decide +kernel) i j d

lemma gap_ne (i j : Label) (d : i≠j) : gap i j≠0 := by
  unfold gap
  split
  · exact apart i j d
  · exact apart j i d.symm

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}

namespace Near

variable (h : Near A G)
include h

lemma base : At4 A G.X nodes := by
  intro i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl
  · exact .zero
  · exact .nat 2
  · exact h.x
  exact h.y

lemma delta (i j : Label) : Falls A |G.X j-G.X i| (gap i j) := by
  have u : StrictMono G.X := (G.seed 0 0).separate
  unfold gap
  split
  next e => rw [abs_of_pos (sub_pos.mpr (u e))];exact (h.base j).sub (h.base i)
  next e =>
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (u.monotone (le_of_not_gt e)))]
    exact (h.base i).sub (h.base j)

lemma radii (i j : Label) : Falls A (baseEdges G.X i j) (cube i j) := by
  by_cases e : i=j
  · subst j
    simpa [baseEdges,cube,gap] using (LineSite.Falls.zero (A:=A))
  exact ((h.delta i j).inv (gap_ne i j e)).pow 3

lemma square (i j : Label) (e : i≠j) :
    Falls A ((G.X j-G.X i)^2)⁻¹ (sq i j) :=
  (((h.base j).sub (h.base i)).pow 2).inv (pow_ne_zero _ (apart i j e))

lemma bit : Falls A G.bit 17 := (h.y.div h.x (by decide)).val (by decide +kernel)

lemma tip : Falls A G.tip 2 :=
  ((h.y.sub (.nat 2)).div (h.x.sub (.nat 2)) (by decide)).val (by decide +kernel)

lemma determinant {t : ℝ} {a : K31} (k : Falls A t a) :
    Falls A (G.D t) (a*(a-17)*(a-2)) :=
  (k.mul (k.sub h.bit)).mul (k.sub h.tip)

end Near

end

end LineEven
