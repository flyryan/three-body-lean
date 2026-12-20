import FastFlowPlane

/-! Keeping the original finite span throughout the reduction. -/
namespace Three.FastTerms
noncomputable section
open Filter Topology Set PoleClock FastTurn PoleChart RealPhase RealPhase.Data FastSlide FastFlow FastRow
abbrev Signal := RealPhase.State → ℝ → ℝ
abbrev Span := Submodule ℝ (ℝ → ℝ)
variable {m : Data} {S : Set Snapshot} {c d : ℝ} {J : Set ℝ} {M N : Span}
variable {F G P Q : Signal} {v u : ℝ → ℝ} {g : Phase}


def term (f : Phase) (v : ℝ → ℝ) : Signal :=
  fun x t => observe x f * v t

def rate (m : Data) (c : ℝ) (f : Phase) (v u : ℝ → ℝ) : Signal :=
  fun x t => c * observe x (m.derivative f) * v t + observe x f * u t

/-- A finite sum of products of a phase polynomial and a time function.
The second output keeps the full derivative in both variables. -/
inductive SumOf (m : Data) (c : ℝ) (J : Set ℝ) (M : Span) : Signal → Signal → Prop
  | atom (f : Phase) {v u : ℝ → ℝ} (h : v ∈ M) (k : ∀ t ∈ J, HasDerivAt v (u t) t) :
      SumOf m c J M (term f v) (rate m c f v u)
  | plus {F G P Q : Signal} (a : SumOf m c J M F P) (b : SumOf m c J M G Q) :
      SumOf m c J M (F+G) (P+Q)

theorem SumOf.enlarge (h : SumOf m c J M F P) (a : M ≤ N) : SumOf m c J N F P := by
  induction h with
  | atom f h k => exact .atom f (a h) k
  | plus _ _ x y => exact .plus x y

theorem SumOf.finite (h : SumOf m c J M F P) :
    ∃ N : Span, N.FG ∧ N ≤ M ∧ SumOf m c J N F P := by
  induction h with
  | @atom f v u h k =>
    exact ⟨Submodule.span ℝ {v},Submodule.fg_span_singleton _,
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h),
      .atom f (Submodule.subset_span (Set.mem_singleton v)) k⟩
  | plus _ _ x y =>
    obtain ⟨A,a,u,s⟩ := x
    obtain ⟨B,b,v,t⟩ := y
    exact ⟨A⊔B,a.sup b,sup_le u v,.plus (s.enlarge le_sup_left) (t.enlarge le_sup_right)⟩

theorem SumOf.slice (h : SumOf m c J M F P) (s : ∀ z ∈ S, m.Valid z) (t : ℝ) :
    ∃ g : Phase, ∀ z ∈ relative '' S, F z t = observe z g := by
  induction h with
  | @atom f v u _ _ =>
    refine ⟨f * sc (v t),?_⟩
    rintro _ ⟨z,k,rfl⟩
    rw [map_mul,read_scalar (s z k)]
    rfl
  | plus _ _ x y =>
    obtain ⟨a,u⟩ := x
    obtain ⟨b,v⟩ := y
    exact ⟨a+b,fun z k => by simp only [Pi.add_apply,map_add,u z k,v z k]⟩

end
end Three.FastTerms
