import IsoEqualDifferentiate

/-! A three-reading test gives equality through all derivative orders. -/
namespace Three.IsoEqual
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial IsoJets
variable {R : Type} [CommRing R] {φ : Phase →+* R} {m : Data} {h : ℝ} {r q : Snapshot}
  {S : Set Snapshot} {e f : Edge} {n : ℕ} {ℓ : V ℝ}


lemma step {a : Edge → Phase} (b : Same (observe (relative r)) a)
    (c : ∀ e f,evaluate m r n (m.derivative (a e))=evaluate m r n (m.derivative (a f))) :
    Same (evaluate m r (n+1)) a := by
  intro e f
  rw [←sub_eq_zero,←map_sub]
  apply IsoJets.raise
  · rw [map_sub,b e f,sub_self]
  rw [m.law.sub,map_sub,c e f,sub_self]

theorem all_orders (v : m.Valid r) (p : test r) (n : ℕ) : Record (evaluate m r n) := by
  have init :=(measured v).mpr p
  induction n with
  | zero =>
    have h {a : Edge → Phase} (l : Same (observe (relative r)) a) :
        Same (evaluate m r 0) a := by
      intro e f
      rw [←sub_eq_zero,←map_sub]
      exact initial (by rw [map_sub,l e f,sub_self])
    exact ⟨h init.distances,h init.rates,h init.speeds⟩
  | succ n ih =>
    have k:=inverse v ih.distances
    constructor
    · apply step init.distances
      intro e f
      rw [dlength,dlength,map_mul,map_mul,ih.rates e f]
    · apply step init.rates
      intro e f
      rw [drate m k,drate m k,ih.distances e f,ih.speeds e f]
    apply step init.speeds
    intro e f
    rw [dspeed m k,dspeed m k,ih.rates e f]

theorem sufficient (v : m.Valid r) (p : test r) (i : q∈hull m r) : test q := by
  have h {a : Edge → Phase} (y : ∀ n, Same (evaluate m r n) a) :
      Same (observe (relative q)) a := by
    intro e f
    rw [←sub_eq_zero,←map_sub]
    exact i.2 (forever fun n=>by rw [map_sub,y n e f,sub_self])
  have z:=all_orders v p
  exact (measured i.1).mp ⟨h (fun n=>(z n).distances),
    h (fun n=>(z n).rates),h (fun n=>(z n).speeds)⟩

end
end Three.IsoEqual
