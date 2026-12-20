import LineOrderArrange

/-! A real velocity variation in the original labeling of all three bodies -/
namespace Three.LineOrder
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex ComplexConjugate
variable {E : Type} [Field E] {c : ℝ →+* E} {a w : ℂ} {g : Mix E} {f : Mix ℝ} {σ : Edge → ℝ} {x y u v : E} {F : E → E} {m : Data} {h : ℝ}


def charge (m : Data) (i : I) := m.coupling (Mix.edge i)

structure Rows [LinearOrder E] (c : ℝ →+* E) (x y u v : E) (F : E → E) (m : Data)
    (h : ℝ) (f : Mix ℝ) (σ : Edge → ℝ) : Prop where
  law : Law F
  fixed : ∀ z, F (c z) = 0
  sign : Signed σ
  pos : ∀ i, 0 < gap c x y (normal f σ i)
  xdot : F x = u
  ydot : F y = v
  energy : u^2+v^2 = 2*(c h + Umbilic.total fun i => pot c x y (normal f σ i) (charge m i))
  udot : F u = Umbilic.total (fun i => ax c x y (normal f σ i) (charge m i))
  vdot : F v = Umbilic.total (fun i => ay c x y (normal f σ i) (charge m i))

lemma Rows.system [LinearOrder E] (d : Rows c x y u v F m h f σ) {i j k : I}
    (a : Route f σ E i j k) :
    LineReal.System c x y u v F h (normal f σ i) (normal f σ j)
      (charge m i) (charge m j) (charge m k) := by
  refine ⟨d.law,d.fixed,d.xdot,d.ydot,?_,?_,?_,(d.pos i).ne',(d.pos j).ne',?_⟩
  · rw [d.energy,a.perm,a.ordered,←add_assoc,←add_assoc]
  · rw [d.udot,a.perm,a.ordered]
  · rw [d.vdot,a.perm,a.ordered]
  rw [←a.ordered]
  exact (d.pos k).ne'

theorem Rows.change [LinearOrder E] [IsStrictOrderedRing E]
    (d : Rows c x y u v F m 0 f σ) (k : x*v-y*u ≠ 0) : Flex F x y u v := by
  obtain ⟨i,j,l,p⟩ := arrange d.sign d.pos
  exact LineFlex.ordered (d.system p) (normal_independent d.sign f i j p.distinct)
    (m.coupling_pos _) (m.coupling_pos _) (m.coupling_pos _) k

end
end Three.LineOrder
