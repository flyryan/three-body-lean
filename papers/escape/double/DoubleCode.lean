import DoubleScale
import OutwardDates

/-! All seventeen readings are polynomials in the time and the two
ordinary positive distance lifts used by Several Dates. -/
namespace Three.DoubleCode
noncomputable section
open RealPhase (Point State Symbols)
open ExitWave DoubleScale DoubleClock DoublePanel Outward.Example MvPolynomial
variable {v : Point}

def slot : Fin 2 → Bool := ![false,true]
def index (d : Bool) : Fin 2 := if d then 1 else 0
lemma slot_index (d : Bool) : slot (index d)=d := by cases d <;> rfl

abbrev Code := Sampled.Poly 2
def mark (T : ℝ) (z : Bool → State) : Sampled.Var 2 → ℝ
  | none => T
  | some (i,j) => TailPair.scalar (z (slot i)) j

def point (T : ℝ) (z : Bool → State) := eval (mark T z)

lemma block (T : ℝ) (z : Bool → State) (d : Bool) (f : MvPolynomial Symbols ℝ) :
    point T z (Sampled.block (index d) f) = eval (TailPair.scalar (z d)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [Sampled.block,eval₂Hom_C,point,eval_C,eval_C]
  | add a b h w => rw [map_add,map_add,h,w,map_add]
  | mul_X a j h =>
    rw [map_mul,map_mul,h,Sampled.block,eval₂Hom_X',point,eval_X,mark,slot_index,map_mul,eval_X]

def regular (v : Point) (z : Bool → State) := ∀ d, ExitImpulse.regular v (z d).1

lemma rep {f : Point → Point → ℝ} (d : Bool) (r : ExitForm.Rep 1 v f) :
    ∃ a : Code, ∀ T z,regular v z → point T z a=f (z d).1 (z d).2 := by
  obtain ⟨P,l⟩ := r
  obtain ⟨a,rfl⟩ := RealPhase.onto P
  refine ⟨Sampled.block (index d) a,fun T z u => ?_⟩
  rw [block,←ExitCone.at_symbols (u d).apart]
  simpa only [one_smul] using l _ (z d).2 (u d)

lemma subtract (v : Point) (d : Bool) (L : Observe) :
    ∃ a : Code, ∀ T z,regular v z → point T z a=L ((z d).1-(rate d*T) • v) := by
  obtain ⟨a,w⟩ := rep d (ExitForm.pos one_pos v L)
  refine ⟨a-C (rate d)*X none*C (L v),fun T z h => ?_⟩
  rw [map_sub,w _ _ h,map_mul,map_mul,point,eval_C,eval_C,eval_X,mark,map_sub,map_smul,
    smul_eq_mul]

lemma entry (v : Point) (A : Observe) (M N : Five → Observe) (j : Labels) :
    ∃ a : Code, ∀ T z,regular v z → point T z a=frame v A M N T z j := by
  rcases j with _|(_|j)
  · exact rep false (ExitForm.pos one_pos v A)
  · exact ⟨X none,fun T z _ => eval_X _⟩
  rcases j with j|⟨d,j⟩
  · obtain ⟨a,l⟩ := subtract v true (observe v true j)
    obtain ⟨b,r⟩ := subtract v false (observe v false j)
    exact ⟨a+b,fun T z h => by rw [map_add,l _ _ h,r _ _ h];rfl⟩
  exact rep d (ExitBundleChart.entry one_pos m v (off v) 1 A A M N (some (some (some j))))

theorem encode (v : Point) (A : Observe) (M N : Five → Observe) :
    ∃ a : Labels → Code, ∀ T z,regular v z → ∀ f : MvPolynomial Labels ℝ,
      point T z (eval₂Hom C a f)=eval (frame v A M N T z) f := by
  choose a w using entry v A M N
  refine ⟨a,fun T z u f => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C c => rw [eval₂Hom_C,point,eval_C,eval_C]
  | add x y l r => rw [map_add,map_add,l,r,map_add]
  | mul_X x j l => rw [map_mul,map_mul,l,eval₂Hom_X',w _ _ _ u,map_mul,eval_X]

end
end Three.DoubleCode
