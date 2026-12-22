import IsoSamplePin

/-! In a preserved isosceles family, algebraic velocity functions force equal sides. -/
namespace Three.IsoSample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


open Umbilic

theorem equal_at [CharZero E] [LinearOrder E] [IsStrictOrderedRing E]
    (w : Ruler.At m h 0 S φ) (u : m.Persists S) (a : Match m t S)
    (n : ∃ r∈S,area r≠0) (al : algebraicRates S) :
    base φ t=side φ t := by
  obtain ⟨F,o⟩:=Jacobi.time w.level u w.kernel
  obtain ⟨b,d,q⟩:=realize w a n o
  exact q.rigid (fun _ l g=>pinned w al l g)

def Equal (S : Set Snapshot) :=
  ∀ r∈S, ∀ e j,RealPhase.dist r.1.pair e=RealPhase.dist r.1.pair j

lemma all_lengths {q : Point} (t : Edge)
    (a : RealPhase.dist q t=RealPhase.dist q (Axial.left t))
    (b : RealPhase.dist q (Axial.left t)=RealPhase.dist q (Axial.right t)) :
    ∀ e j,RealPhase.dist q e=RealPhase.dist q j := by
  have r : ∀ e, RealPhase.dist q e=RealPhase.dist q t := by
    intro e
    have y : e=t ∨ e=Axial.left t ∨ e=Axial.right t := by cases t <;> cases e <;> decide
    rcases y with rfl|rfl|rfl
    · rfl
    · exact a.symm
    exact (a.trans b).symm
  exact fun e j=>(r e).trans (r j).symm

theorem equal (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0) (a : m.isosceles S)
    (al : algebraicRates S) : Equal S := by
  obtain ⟨t,b⟩:=Axial.choose.mp a
  obtain ⟨U,k,_⟩:=Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h 0 S (germAt U):=⟨s,k⟩
  have v := equal_at w u b n al
  rw [base,side,←sub_eq_zero,←map_sub,w.vanishes] at v
  intro r i
  have e:=v _ (Set.mem_image_of_mem relative i)
  rw [map_sub,Jacobi.root_value (w.valid r i),Jacobi.root_value (w.valid r i),sub_eq_zero] at e
  exact all_lengths t e (b.dist r i)

theorem changing (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0) (a : m.isosceles S)
    (b : ¬Equal S) : ¬algebraicRates S := fun f => b (equal s p u n a f)

end
end Three.IsoSample
