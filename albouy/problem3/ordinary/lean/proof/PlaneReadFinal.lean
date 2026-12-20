import PlaneReadZero

/-! The density and measure assertions concern real physical readings, with nonempty interior of feasibility. -/
namespace Three.PlaneRead
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction _root_.Three.RealPhase.Data.Radial PlaneGap Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {S T : Set Snapshot} {r : Snapshot} {ι : Type} {v : ι → Phase} {f : Phase}


variable {A : Axes n}

theorem jointly {P Q : Coord → Prop} (a : typical P) (b : typical Q) :
    typical fun w => P w ∧ Q w := by
  obtain ⟨S,o,d,x,k⟩ := a
  obtain ⟨T,c,u,y,l⟩ := b
  refine ⟨S ∩ T,o.inter c,?_,x.and y,fun w g => ⟨k w g.1,l w g.2⟩⟩
  exact d.inter_of_Gδ o c u

theorem meets {P : Snapshot → Prop} (a : compatible n ℓ) (e : widespread m h ℓ A P) :
    ∃ w r, lift m h ℓ A w r ∧ P r := by
  obtain ⟨z,k⟩ := room m h a A
  obtain ⟨w,g,l⟩ := typical.meet e k
  obtain ⟨r,b⟩ := realized a g
  exact ⟨w,r,b,l r b⟩

theorem outside {P : Snapshot → Prop} (a : compatible n ℓ) (e : widespread m h ℓ A P)
    (b : f ∉ equationsOf (slice m h ℓ n)) :
    ∃ w r, lift m h ℓ A w r ∧ P r ∧ observe (relative r) f ≠ 0 := by
  obtain ⟨z,k⟩ := room m h a A
  obtain ⟨w,g,u,v⟩ := (jointly e (avoid a A (b:=fun _ : Unit => f) (fun _ => b))).meet k
  obtain ⟨r,l⟩ := realized a g
  exact ⟨w,r,l,u r l,v r l ()⟩

theorem dense {P : Snapshot → Prop} (a : compatible n ℓ) (e : widespread m h ℓ A P) :
    equationsOf {r ∈ slice m h ℓ n | P r} = equationsOf (slice m h ℓ n) := by
  refine le_antisymm ?_ (Family.antitone (fun _ k => k.1))
  intro f x
  by_contra b
  obtain ⟨_,r,l,g,y⟩ := outside a e b
  exact y (x _ ⟨r,⟨l.1,g⟩,rfl⟩)

theorem at_zero (m : Data) (h : ℝ) (j : n ≠ 0) (A : Axes n) :
    (∃ z, {w | ∃ r, lift m h 0 A w r} ∈ 𝓝 z) ∧
    widespread m h 0 A (ZeroPlane.Physical m h n) := by
  have a : compatible n 0 := ⟨j,cross_zero _⟩
  obtain ⟨z,k⟩ := room m h a A
  exact ⟨⟨z,Filter.mem_of_superset k (fun _ v => realized a v)⟩,typical_plane m h j A⟩

end
end Three.PlaneRead
