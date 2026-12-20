import OrientTransfer

/-! A polynomially dense ordinary motion on each prescribed joint level outside a countable set of products. -/
namespace Three.Orient
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace SpinEnergy Filter Topology
variable {m : Data} {r z : Snapshot} {n x y : V ℝ} {I : Set ℝ} {Q W : ℝ → Triple} {s t : ℝ} {k : ℕ} {c : Fin k → ℝ} {D : Set ℝ}


variable {h : ℝ} {ℓ : V ℝ} {K : Subfield ℝ}

def OnLevel (m : Data) (D : Set ℝ) (h : ℝ) (ℓ : V ℝ) :=
  ∃ r ∈ m.shell h ℓ, Runs m r D

theorem prescribe (s : SolvedMagnitude m D h (ℓ ⋆₃ ℓ)) : OnLevel m D h ℓ := by
  obtain ⟨r,u,v,g⟩ := s
  obtain ⟨n,w,j⟩ := match_axis (x:=m.angular r.1 r.2) (y:=ℓ) v
  have b := runs w g
  refine ⟨_,⟨b.1,(SpanSpace.energy m n r.1 r.2).trans u,?_⟩,b⟩
  exact (angular m w r.1 r.2).trans j

theorem levels (m : Data) (d : D.Countable) :
    ∃ T : Set ℝ, T.Countable ∧ ∀ (h : ℝ) (ℓ : V ℝ),
      ℓ ≠ 0 → h * (ℓ ⋆₃ ℓ) ∉ T → OnLevel m D h ℓ := by
  obtain ⟨T,k,g⟩ := SpinRange.magnitudes m d
  exact ⟨T,k,fun h _ v j => prescribe (g h _ (norm_positive v) j)⟩

theorem field (b : ScaleScalar.Mass K m) (a : ℓ ≠ 0)
    (t : Transcendental K (h*(ℓ ⋆₃ ℓ))) : OnLevel m (K : Set ℝ) h ℓ :=
  prescribe (SpinRange.field b (norm_positive a) t)

theorem algebraic (b : ScaleScalar.Mass ScaleScalar.A m) (a : ℓ ≠ 0)
    (t : Transcendental ℚ (h*(ℓ ⋆₃ ℓ))) : OnLevel m (ScaleScalar.A : Set ℝ) h ℓ :=
  prescribe (SpinRange.algebraic b (norm_positive a) t)

theorem physical (p : OnLevel m D h ℓ) :
    ∃ I Q W, (0:ℝ) ∈ I ∧ m.CartesianMotion I Q W ∧ (Q 0,W 0) ∈ m.shell h ℓ ∧
      Runs m (Q 0,W 0) D ∧ ScaleFamily.Covers m (Q 0,W 0) ∧
      equationsOf (Trace.arc I Q W) = equationsOf (m.shell h ℓ) ∧
      cartEquations (Trace.arc I Q W) = cartEquations (m.shell h ℓ) := by
  obtain ⟨r,v,g⟩ := p
  obtain ⟨I,Q,W,a,j,t⟩ := SpinEnergy.exists_arc g
  refine ⟨I,Q,W,a,t,by rw [j];exact v,by rw [j];exact g,?_,?_⟩
  · rw [j];exact SpinEnergy.covers g
  have b := KeplerScale.single g.1 g.2.1 t a (congrArg (fun z : Snapshot => z.1.pair) j)
    (congrArg (fun z : Snapshot => z.2.pair) j)
  rw [ScaleField.shellAt,m.centered_body v.1.2.1,m.centered_body v.1.2.2,v.2.1,v.2.2] at b
  exact b

end
end Three.Orient
