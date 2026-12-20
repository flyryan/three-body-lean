import FamilyRates

/-! Three coordinate rotations generate all infinitesimal rotations.
On functions, the commutator of the two vector fields has the
reversed cross product as its axis. -/
namespace Three.RealPhase.Data.Axes
noncomputable section

def combine (D : Fin 3 → Phase → Phase) (ω : V ℝ) (p : Phase) :=
  sc (ω 0)*D 0 p+sc (ω 1)*D 1 p+sc (ω 2)*D 2 p

variable {D : Fin 3 → Phase → Phase} {Z : Phase → Phase} {m : Data} {ω : V ℝ}
  (s : ∀ i, m.Spin (unit i) (D i))
include s

lemma law (ω) : Law (combine D ω) :=
  (((s 0).change.law.scale _).plus ((s 1).change.law.scale _)).plus ((s 2).change.law.scale _)

lemma real (ω) (r) : combine D ω (sc r)=0 := by
  simp only [combine,(s 0).const,(s 1).const,(s 2).const,mul_zero,add_zero]

lemma vector (ω) {x} (u : x∈columns) :
    combine D ω ∘ x=(sc ∘ ω) ×₃ x := by
  have e : sc ∘ ω=sc (ω 0) • (sc ∘ unit 0)+sc (ω 1) • (sc ∘ unit 1)+
      sc (ω 2) • (sc ∘ unit 2) := by
    funext i
    fin_cases i <;> simp [unit]
  rw [e,sum_cross,sum_cross,scaled_cross,scaled_cross,scaled_cross,
    ←(s 0).turns _ u,←(s 1).turns _ u,←(s 2).turns _ u]
  rfl

lemma detects (a : Law Z) (v : ∀ r, Z (sc r)=0)
    (t : ∀ x∈columns, Z ∘ x=(sc ∘ ω) ×₃ x) (f) :
    Z f=combine D ω f := by
  apply sub_eq_zero.mp
  apply by_columns (a.minus (law s ω)) (fun r => by rw [v,real s,sub_zero]) _ f
  intro x k
  exact funext fun i => sub_eq_zero.mpr (congrFun ((t x k).trans (vector s ω k).symm) i)

lemma expansion (a : m.Spin ω Z) (f) :
    Z f=combine D ω f := detects s a.change.law a.const a.turns f

set_option maxHeartbeats 600000 in
lemma exchange (i j : Fin 3) (f) :
    D i (D j f)-D j (D i f)=combine D (unit j ×₃ unit i) f := by
  change bracket (D i) (D j) f=_
  refine detects (ω:=unit j ×₃ unit i) s (law_bracket (s i).change.law (s j).change.law) ?_ ?_ f
  · intro r
    rw [bracket,(s i).const,(s j).const,(s i).change.law.zero,(s j).change.law.zero,sub_zero]
  intro x k
  have eq (u v : Fin 3) : D u ∘ (D v ∘ x)=(sc ∘ unit v) ×₃ ((sc ∘ unit u) ×₃ x) := by
    rw [(s v).turns _ k,dif_cross (s u).change.law,(s u).turns _ k,
      show D u ∘ (sc ∘ unit v)=0 from funext fun _ => (s u).const _,zero_cross,zero_add]
  change (D i ∘ (D j ∘ x))-(D j ∘ (D i ∘ x))=_
  rw [eq,eq,map_cross,double_cross,double_cross,cross_double,dot_comm (sc ∘ unit i) (sc ∘ unit j),
    dot_comm x (sc ∘ unit j),dot_comm x (sc ∘ unit i)]
  abel

end
end Three.RealPhase.Data.Axes
