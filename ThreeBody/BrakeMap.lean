module

public import ThreeBody.ReleaseCongruence

/-! # The first-lineup map at a fixed release energy is injective -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

abbrev Triple := ℝ × ℝ × ℝ

def distances (Q : Bodies E) : Triple :=
  (‖leftGap Q‖,‖rightGap Q‖,‖Q.2.2-Q.1‖)

omit [InnerProductSpace ℝ E] in
lemma distances_eq : distances Q = distances V ↔ SameDistances Q V := by
  simp only [distances,Prod.mk.injEq,SameDistances]

def OnLine (s : Triple) :=
  s.1+s.2.1 = s.2.2 ∨ s.1+s.2.2 = s.2.1 ∨ s.2.1+s.2.2 = s.1

lemma line_distances (h : lineup Q) : OnLine (distances Q) := by
  obtain ⟨u,a,b,ha,hb⟩ := h
  have hc := (gap_sum Q).symm
  rw [ha,hb,← add_smul] at hc
  simp only [OnLine,distances,ha,hb,hc,norm_smul,Real.norm_eq_abs,← add_mul]
  have hl : |a|+|b|=|a+b| ∨ |a|+|a+b|=|b| ∨ |b|+|a+b|=|a| := by
    simp only [abs_eq_max_neg]
    grind
  rcases hl with h|h|h
  · exact Or.inl (congrArg (· * ‖u‖) h)
  · exact Or.inr (.inl (congrArg (· * ‖u‖) h))
  exact Or.inr (.inr (congrArg (· * ‖u‖) h))

/-- We retain absolute distances and the three body labels.
The energy is fixed at -h. -/
def Domain (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Masses) (h : ℝ) :=
  {s : Triple // ∃ Q : Bodies E, triangle Q ∧ M.binding Q = h ∧ distances Q = s}

def Realizes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Masses) (h : ℝ) (s y : Triple) :=
  ∃ (T : ℝ) (q v : ℝ → Bodies E), FirstContact M T q v ∧ M.binding (q 0) = h ∧
    distances (q 0) = s ∧ distances (q T) = y

variable {h : ℝ} {s y z : Triple}

theorem Realizes.unique (h₁ : Realizes E M h s y) (h₂ : Realizes E M h s z) : y = z := by
  obtain ⟨T,q,v,H,_,hQ,rfl⟩ := h₁
  obtain ⟨S,p,w,G,_,hP,rfl⟩ := h₂
  exact distances_eq.mpr (H.determined G (distances_eq.mp (hQ.trans hP.symm))).2

theorem Realizes.injective {s' : Triple} (h₁ : Realizes E M h s y)
    (h₂ : Realizes E M h s' y) : s = s' := by
  obtain ⟨T,q,v,H,ha,rfl,hQ⟩ := h₁
  obtain ⟨S,p,w,G,hb,rfl,hP⟩ := h₂
  obtain ⟨_,he⟩ := H.inverse G.toContact (distances_eq.mp (hQ.trans hP.symm)) (ha.trans hb.symm)
  exact distances_eq.mpr (he 0 (left_mem_Icc.mpr H.time.le))

variable [CompleteSpace E]

theorem map_exists (X : Domain E M h) : ∃ y, Realizes E M h X.val y := by
  obtain ⟨Q,hq,hb,hd⟩ := X.property
  obtain ⟨q,v,he,H⟩ := first_contact M hq
  exact ⟨_,_,q,v,H,by rw [he];exact hb,by rw [he];exact hd,rfl⟩

def firstMap (X : Domain E M h) : Triple := Classical.choose (map_exists X)

theorem firstMap_spec (X : Domain E M h) : Realizes E M h X.val (firstMap X) :=
  Classical.choose_spec (map_exists X)

theorem firstMap_iff (X : Domain E M h) (Y : Triple) :
    firstMap X = Y ↔ Realizes E M h X.val Y := by
  constructor
  · rintro rfl;exact firstMap_spec X
  exact (firstMap_spec X).unique

theorem firstMap_line (X : Domain E M h) : OnLine (firstMap X) := by
  obtain ⟨T,q,v,H,_,_,he⟩ := firstMap_spec X
  rw [← he]
  exact line_distances H.line

theorem firstMap_injective (M : Masses) (h : ℝ) :
    Function.Injective (firstMap (E := E) (M := M) (h := h)) := by
  intro X Y he
  exact Subtype.ext ((firstMap_spec X).injective ((firstMap_iff Y _).mp he.symm))

end ThreeBody.Release
