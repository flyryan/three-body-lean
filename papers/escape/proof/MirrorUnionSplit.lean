import EqualOrbitFinal

/-! Collinear states cannot alternate with another prescribed algebraic geometry on one prime family. -/
namespace Three.MirrorUnion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial IsoCartesian
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def geometry (m : Data) (r : Snapshot) :=
  area r=0 ∨ (∀ e f, RealPhase.dist r.1.pair e=RealPhase.dist r.1.pair f) ∨
    m.angular r.1 r.2=0 ∧ ∃ t,equalAt t r

def within (m : Data) (S : Set Snapshot) := ∀ r∈S,geometry m r

def test (m : Data) (r : Snapshot) :=
  LineComplete.permitted m r ∨ IsoEqual.test r ∨
    m.angular r.1 r.2=0 ∧ m.isosceles {r}

def gaps := gapVar .x*gapVar .y*gapVar .z

lemma criterion (u : m.Valid r) :
    observe (relative r) gaps=0 ↔ ∃ t,equalAt t r := by
  rw [gaps,map_mul,map_mul,mul_eq_zero,mul_eq_zero,
    gap_read u,gap_read u,gap_read u]
  constructor
  · rintro ((a|a)|a)
    · exact ⟨.x,a⟩
    · exact ⟨.y,a⟩
    exact ⟨.z,a⟩
  rintro ⟨t,a⟩
  cases t
  · exact .inl (.inl a)
  · exact .inl (.inr a)
  exact .inr a

lemma away (z : ∀ r∈S,m.Valid r) (q : (equationsOf S).IsPrime)
    (n : ¬Straight S) (g : Phase)
    (a : ∀ r∈S,area r≠0 → observe (relative r) g=0) : g∈equationsOf S := by
  by_contra k
  apply n
  intro r i
  rw [←read_area (z r i)]
  funext j
  have y : normalXY j*g∈equationsOf S := by
    rintro _ ⟨b,l,rfl⟩
    rw [map_mul]
    by_cases v : area b=0
    · have e:=congrFun ((read_area (z b l)).trans v) j
      exact mul_eq_zero_of_left e _
    exact mul_eq_zero_of_right _ (a b l v)
  exact (q.mem_or_mem y).resolve_right k _ (Set.mem_image_of_mem relative i)

end
end Three.MirrorUnion
