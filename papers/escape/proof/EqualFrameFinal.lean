import EqualFrameLevel

/-! The oriented normal is fixed on the entire equilateral algebraic family through the launch. -/
namespace Three.EqualFrame
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial Ruler
variable {E : Type} [Field E] {X Y U W : V E} {D : E → E} {φ : Phase →+* E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


variable {b : Snapshot}

theorem directions [CharZero E] (w : Ruler.At m h ℓ (hull m r) φ) (v : m.Valid r)
    (a : IsoSample.Equal (hull m r)) (i : b∈hull m r) : Fixed (axisAt r) b := by
  obtain ⟨D,d,f⟩:=w.flow (persistent m r)
  obtain ⟨l,g,j⟩:=fixed (record w (persistent m r) a) d f
  have e : axisAt b=axisAt r := by
    rw [←read i.1,←read v]
    exact funext fun z=>LineKepler.constant w v i f (lift z) (congrFun l z)
  have c : (observe (relative b) ∘ lift) ×₃ A (observe (relative b))=
      A (observe (relative b))+B₂ (observe (relative b))+B₂ (observe (relative b)) :=
    transfer w i g
  have k : (observe (relative b) ∘ lift) ×₃ P (observe (relative b))=
      P (observe (relative b))+Q (observe (relative b))+Q (observe (relative b)) :=
    transfer w i j
  rw [read i.1,e,xa i.1,ya i.1] at c
  rw [read i.1,e,pa i.1,wa i.1] at k
  exact ⟨e,c,k⟩

theorem family (v : m.Valid r) (a : IsoEqual.test r) :
    axisAt r ⋆₃ axisAt r=3 ∧ ∀ b∈hull m r, Fixed (axisAt r) b := by
  have y : r∈m.shell (m.energy r.1 r.2) (m.angular r.1 r.2):=⟨v,rfl,rfl⟩
  obtain ⟨T,k,_⟩:=Jacobi.generic (W:=relative '' hull m r) ((same_prime (level y)).mp (cart_prime y))
  have w : Ruler.At m (m.energy r.1 r.2) (m.angular r.1 r.2) (hull m r) (germAt T):=⟨level y,k⟩
  have c:=(of_record ((IsoEqual.measured v).mpr a)).length
  rw [xa v,ya v] at c
  exact ⟨c,fun _ i=>directions w v ((IsoEqual.exact_hull v).mpr a) i⟩

end
end Three.EqualFrame
