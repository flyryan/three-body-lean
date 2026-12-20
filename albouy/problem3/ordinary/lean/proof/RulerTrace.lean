import RulerReflection

/-! The common directed-gap ratio and the two velocity possibilities apply to the entire algebraic family of an ordinary rotating collinear arc. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Restriction Ruler
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}
  (c : m.CartesianMotion I p v) (j : s∈I)
include c j


lemma straight_hull (a : ∀ t∈I, area (p t,v t)=0) : Straight (hull m (p s,v s)) := by
  have b (i) : normalXY i∈equationsOf (hull m (p s,v s)) := by
    rw [equations (valid c _ (holds j)),←exact_ideal c j]
    exact on_arc.mpr (fun t w => congrFun ((read_area (valid c _ (holds w))).trans (a _ w)) i)
  intro r k
  rw [←read_area (m:=m) k.1]
  funext i
  exact b i _ (Set.mem_image_of_mem relative k)

theorem line_motion (a : ∀ t∈I, area (p t,v t)=0) (l : m.angular (p s) (v s)≠0) :
    let T := hull m (p s,v s)
    (∃ (t k : ℝ) (j : V ℝ), t≠0 ∧ 1+t≠0 ∧ 0<k ∧ j≠0 ∧
      ∀ r∈T, Ruler.y r.1.pair=t • Ruler.x r.1.pair ∧ Ruler.y r.2.pair=t • Ruler.x r.2.pair ∧
        Ruler.x r.1.pair ×₃ Ruler.x r.2.pair=j ∧
        (m.acceleration r.1).pair=(-k/(len (Ruler.x r.1.pair))^3) • r.1.pair) ∧
    ∀ q v w : Triple, (q,v)∈T → (q,w)∈T → w=v ∨ w=reflection m q v := by
  have h := at_level c j (holds j)
  have u := straight_hull c j a
  exact ⟨kepler (level h) (cart_prime h) (persistent m _) l u,
    at_most_two (level h) (cart_prime h) (persistent m _) l u⟩

theorem middle_motion (l : m.angular (p s) (v s)=0)
    (k : (cartEquations (arc I p v)).height=(positionEquations (arc I p v)).height+5) :
    let T := hull m (p s,v s)
    (Straight T ∨ m.isosceles T) ∧ Axial.tangent T := by
  have h : (p s,v s)∈m.shell (m.energy (p s) (v s)) 0 :=
    ⟨valid c _ (holds j),rfl,l⟩
  obtain ⟨a,b⟩ := same_equations c j
  rw [a,b] at k
  exact (middle_complete (level h) (cart_prime h) (closed h) k).mp (persistent m _)

end
end Three.RealPhase.Data.Trace
