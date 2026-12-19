import CurveCone

/-! A nonempty open region contains only axial motions of the prime family. Euclidean closure and polynomial vanishing are different tests. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


def realLimit (S : Set Snapshot) (r : Snapshot) :=
  relative r∈closure (relative '' {q∈S | ¬axial q})

def side (x : State) := Ruler.y x.1

lemma side_closed : IsClosed {x : State | side x 2^2≤side x 0^2+side x 1^2} := by
  have f (i : Fin 3) : Continuous (fun x : State => side x i) :=
    (continuous_apply (Sum.inr i)).comp continuous_fst
  exact isClosed_le ((f 2).pow 2) (((f 0).pow 2).add ((f 1).pow 2))

theorem limit_band (b : realLimit (locus m h bowl) r) :
    (r.1.c-r.1.b) 2^2≤(r.1.c-r.1.b) 0^2+(r.1.c-r.1.b) 1^2 := by
  have i : relative '' {q∈locus m h bowl | ¬axial q} ⊆
      {x : State | side x 2^2≤side x 0^2+side x 1^2} := by
    rintro _ ⟨q,⟨k,u⟩,rfl⟩
    have j : q.1.c-q.1.b∈planeEdges (locus m h bowl) := ⟨q,k,u,rfl⟩
    rw [(edge_image m h homogeneous).2,←(edge_image m h homogeneous).1,band] at j
    exact j.2
  exact closure_minimal i side_closed b

theorem missed (m : Data) (h : ℝ) :
    ∃ r∈locus m h bowl, axial r ∧ r.1.c-r.1.b=up ∧
      (∀ n : V ℝ, eval n bowl=0 → Frame.inPlane n r → n=0) ∧
      ¬realLimit (locus m h bowl) r := by
  obtain ⟨r,i,a,j⟩ := every_line m h (show eval 0 bowl=0 by rw [value];norm_num)
    (show up≠0 from fun e => one_ne_zero (congrFun e 2))
  refine ⟨r,i,a,j,?_,?_⟩
  · intro n k v
    by_contra z
    have u := restriction z k v.2.1
    rw [j] at u; norm_num [up] at u
  intro k
  have u := limit_band k
  rw [j] at u; norm_num [up] at u

theorem example_gap (m : Data) (h : ℝ) :
    let S := locus m h bowl
    (m.algebraicOnEnergy h S ∧ m.Persists S ∧ (cartEquations S).IsPrime ∧
      (cartEquations S).height=5) ∧ (∃ r∈S, area r≠0) ∧ ∃ r∈S, ¬realLimit S r := by
  have w := bowl_case m h
  obtain ⟨r,i,_,_,_,k⟩ := missed m h
  exact ⟨⟨w.closed,w.flow,w.prime,by rw [w.k,w.d];norm_num⟩,w.tri,r,i,k⟩

end
end Three.Curve
