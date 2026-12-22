import ApsisPairFinal

/-! Select all points carrying a listed eccentricity vector. -/
namespace Three.ApsisDisk
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisView ApsisImage
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {E E' : Set (V ℝ)}


def disk (k : ℝ) (H : V ℝ) (E : Set (V ℝ)) :=
  ApsisImage.closed E ∧ ∀ A∈E,H ⋆₃ A=0 ∧ A ⋆₃ A≤k^2

def select (k : ℝ) (H : V ℝ) (S : Set Snapshot) (E : Set (V ℝ)) :=
  {r∈S | ApsisView.read k H r∈E}

lemma necessary (f : ApsisView.Frame m k H a B S) (i : T⊆S)
    (p : LineComplete.polynomial m T) (g : m.Persists T) (n : T≠S) :
    disk k H (readings k H T) :=
  ⟨ApsisImage.algebraic f i p g,fun _ x=>⟨perpendicular f i x,
    le_of_not_gt fun y=>n (ApsisFlood.whole f i p g x y)⟩⟩

lemma pick (f : ApsisView.Frame m k H a B S) (i : T⊆S)
    (p : LineComplete.sliced m T) (g : m.Persists T) :
    T=select k H S (readings k H T) :=
  Set.Subset.antisymm (fun r w=>⟨i w,r,w,rfl⟩)
    (fun r w=>(criterion f i p).mp g r w.1 w.2)

lemma realizes (f : ApsisView.Frame m k H a B S) (d : disk k H E) :
    readings k H (select k H S E)=E := by
  apply Set.Subset.antisymm
  · rintro _ ⟨r,y,rfl⟩
    exact y.2
  intro A e
  obtain ⟨r,h,u⟩:=ApsisView.all f (d.2 _ e).1
  exact ⟨r,⟨h,u.symm ▸ e⟩,u⟩

lemma always (f : ApsisView.Frame m k H a B S) (E : Set (V ℝ)) :
    m.Persists (select k H S E) := by
  apply ApsisView.preserved f (T:=select k H S E) (fun _ w=>w.1)
  rintro r v ⟨b,j,e⟩
  exact ⟨v,e ▸ (show ApsisView.read k H b∈E from j.2)⟩

end
end Three.ApsisDisk
