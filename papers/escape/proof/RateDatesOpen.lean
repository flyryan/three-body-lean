import RateHullFinal

/-! The exceptional dates of one free reading are isolated on every ordinary interval. -/
namespace Three.RateDates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateWidth RateChoice RateHull
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}
  {s t : ℝ} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {i : Idx} {f : CartesianRing}


def fails (I : Set ℝ) (p w : ℝ→Triple) (m : Data) (i : Idx) :=
  {t∈I | ¬every p w I m i t}

variable (c : m.CartesianMotion I p w) (j : s∈I) (u : ¬rateEquation (Trace.arc I p w) i)
include c j u

theorem polynomial :
    ∃ P : Phase,P∉equationsOf (Trace.arc I p w) ∧
      ∀ t∈fails I p w m i,Window.along p w P t=0 := by
  obtain ⟨f,k,y⟩:=RateHull.cut c j u
  rw [cart_comap (Trace.valid c)] at k
  refine ⟨cartIn f,k,?_⟩
  rintro t ⟨e,r⟩
  have b : eval (cartVars (p t,w t)) f=0 := Classical.byContradiction fun v=>r (y t e v)
  exact (DFunLike.congr_fun (read_cart (Trace.valid c _ (Trace.holds e))) f).trans b

theorem local_window (y : t∈I) :
    ∀ᶠ x in 𝓝 t,x≠t → every p w I m i x := by
  obtain ⟨_,k,b⟩:=polynomial c j u
  filter_upwards [Window.isolated c k y,c.op.mem_nhds y] with x e a
  exact fun h=>Classical.byContradiction fun g=>e h (b x ⟨a,g⟩)

theorem compact {K : Set ℝ} (a : IsCompact K) (b : K⊆I) :
    (K ∩ fails I p w m i).Finite := by
  obtain ⟨_,n,v⟩:=polynomial c j u
  exact (Window.finite c n a b).subset fun x e=>⟨e.1,v x e.2⟩

end
end Three.RateDates
