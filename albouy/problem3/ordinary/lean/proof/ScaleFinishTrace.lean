import ScaleFinishRates

/-! Every ordinary arc has exactly the polynomial equations of its entire joint level. -/
namespace Three.ScaleFinish
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open ScaleRay ScaleField Sampled ImpulseBridge
variable {m : Data} {q v : Point} {z : State} {n : ℕ} {c : Fin n → ℝ}

def Single (m : Data) (q v : Point) :=
  ∀ {I : Set ℝ} {P V : ℝ → Triple} {s : ℝ}, m.CartesianMotion I P V →
    s ∈ I → (P s).pair = q → (V s).pair = v →
    equationsOf (Trace.arc I P V) = equationsOf (shellAt m (q,v)) ∧
    cartEquations (Trace.arc I P V) = cartEquations (shellAt m (q,v))

theorem single {m : Data} {q v : Point}
    (a : ∀ f : Sampled.Poly 1, arc m q v once f) : Single m q v := by
  intro I P V s U w p b
  have j : (P s,V s) ∈ shellAt m (q,v) := by
    rw [shellAt,←p,←b,m.centered_body (U.center s w),m.centered_body (U.velocity s w)]
    exact ⟨⟨U.apart s w,U.center s w,U.velocity s w⟩,rfl,rfl⟩
  have M : Trace.arc I P V ⊆ shellAt m (q,v) := by
    rintro _ ⟨t,tI,rfl⟩
    exact (m.shell_real _ _).2.1 U w tI j
  have e : equationsOf (Trace.arc I P V) = equationsOf (shellAt m (q,v)) := by
    refine le_antisymm ?_ (fun _ l _ x => l _ (Set.image_mono M x))
    intro f A
    have t := Sampled.zero_mem w once
    have l : ∀ᶠ u in 𝓝 (0:ℝ), Sampled.watch P V s once u (Sampled.lift 0 f) = 0 := by
      filter_upwards [(Sampled.times_open (c:=once) (s:=s) U.op).mem_nhds t] with u e
      have r : readings P V s once u 0 ∈ Trace.arc I P V := Trace.holds (e 0)
      rw [watch,read (m:=m) 0 _ (M r).1]
      exact A _ (Set.mem_image_of_mem _ r)
    have h := a (Sampled.lift 0 f) U w p b t l
    rintro _ ⟨x,g,rfl⟩
    have y := h 0 (fun _ => x) (fun _ => g)
    rwa [read (m:=m) _ _ g.1] at y
  refine ⟨e,?_⟩
  rw [cart_comap (Trace.valid U),cart_comap (m:=m) (show ∀ r ∈ shellAt m (q,v), m.Valid r from
    fun _ h => h.1),e]

theorem trace (m : Data) (h : Apart q) : Typical (Single m q) :=
  (observed m h).mono (fun _ a => single a)

end
end Three.ScaleFinish
