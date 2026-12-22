import LineFiberEvaluation

/-! An Euler launch generates exactly the states with its signed shape and three Kepler constants. -/
namespace Three.LineFiber
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape LineKepler
variable {E F : Type} [Field E] [Field F] {φ : Phase →+* E} {ψ : Phase →+* F} {c : ℝ →+* F}
  {m : Data} {h t : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {l : Place.Link (scalar φ) c}


open LineLaunch

theorem shape (a : m.Valid r) (g : Alike m r t) (z) (i : z∈hull m r) :
    Alike m z t := by
  obtain ⟨J,q,w,j,d,e,k⟩ := m.local_existence i.1
  have h : (q 0,w 0)=z := Prod.ext d e
  have j' : (q 0,w 0)∈hull m r := by rw [h];exact i
  have x := (fixed_iff (t:=t) k j).mp (fun _ l => on_hull a g (persistent m r k j l j'))
  rwa [h] at x

theorem full (a : m.Valid r) (g : Alike m r t) :
    b ∈ hull m r ↔ Same m t r b := by
  have y : r ∈ m.shell (m.energy r.1 r.2) (m.angular r.1 r.2) := ⟨a,rfl,rfl⟩
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' (hull m r)) ((same_prime (level y)).mp (cart_prime y))
  have w : Ruler.At m _ _ (hull m r) (germAt U) := ⟨level y,k⟩
  have d : ∀ z∈hull m r, Same m t r z := fun _ i => readings w a i (shape a g)
  refine ⟨d b,fun i => ?_⟩
  obtain ⟨l,q,v,z⟩ := first_edge w (persistent m r) (g.central a) d i
  refine ⟨i.valid,?_⟩
  rw [←equations a,←w.kernel]
  exact accept w (shape a g) i.valid i.shape q v z

end
end Three.LineFiber
