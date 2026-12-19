import SweepFlow

/-! The finite generator argument for an arbitrary real derivation. -/
namespace Three.RealPhase.Sway
noncomputable section
open Filter Set Topology

/-- The vector of generators has derivative A times itself. -/
structure Equations (D : Phase → Phase) (I : Ideal Phase) where
  n : ℕ
  f : Fin n → Phase
  a : Fin n → Fin n → Phase
  gens : Ideal.span (Set.range f)=I
  dif (i) : D (f i)=∑ j, a i j*f j

lemma equations (D : Phase → Phase) {I} (h : Maintains D I) : Nonempty (Equations D I) := by
  let := phase_noetherian
  obtain ⟨n,f,gen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  have u : Ideal.span (Set.range f)=I := gen
  have g (i) : D (f i)∈Ideal.span (Set.range f) := by
    rw [u]
    apply h
    rw [←u]
    exact Ideal.subset_span (Set.mem_range_self i)
  choose a ha using fun i => Ideal.mem_span_range_iff_exists_fun.mp (g i)
  exact ⟨⟨n,f,a,u,fun i => (ha i).symm⟩⟩

variable {D : Phase → Phase} {I : Ideal Phase}
namespace Equations
variable (e : Equations D I)

abbrev Values := Fin e.n → ℝ
def test (x : State) : e.Values := fun i => observe x (e.f i)
def augmented (x : State × e.Values) : State × e.Values :=
  (field D x.1,fun i => ∑ j, observe x.1 (e.a i j)*x.2 j)

lemma smoothness {x : State × e.Values} (a : regular x.1) :
    ContDiffAt ℝ 1 e.augmented x := by
  apply ContDiffAt.prodMk ((field_smooth D a).comp (f:=Prod.fst) x contDiffAt_fst)
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j _
  exact ((smooth_obs a (e.a i j)).comp (f:=Prod.fst) x contDiffAt_fst).mul
    (show ContDiffAt ℝ 1 (fun u : State × e.Values => u.2 j) x by fun_prop)

lemma vanishing {x : State} (a : regular x) : x∈Zeros I ↔ e.test x=0 := by
  constructor
  · intro h
    funext i
    exact h.2 (e.f i) (e.gens.le (Ideal.subset_span (Set.mem_range_self i)))
  · intro h
    refine ⟨a,?_⟩
    intro p hp
    rw [←e.gens] at hp
    obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_mul,show observe x (e.f i)=0 from congrFun h i,mul_zero]

variable {J : Set ℝ} {z : ℝ → State} (c : Trail D J z)
include c
variable (d : Law D) (a : ∀ r, D (sc r)=0)
include d a

lemma lifted (t) (ht : t∈J) : HasDerivAt (fun u => (z u,e.test (z u)))
    (e.augmented (z t,e.test (z t))) t := by
  apply HasDerivAt.prodMk (c.dif _ ht)
  apply hasDerivAt_pi.mpr
  intro i
  have w := c.chain d a ht (e.f i)
  rw [e.dif,map_sum] at w
  simp only [map_mul] at w
  exact w
omit d a in
lemma trivial (t) (ht : t∈J) : HasDerivAt (fun u => (z u,(0:e.Values)))
    (e.augmented (z t,0)) t := by
  have h : (e.augmented (z t,0)).2=0 := by funext i;simp [augmented]
  exact (show HasDerivAt _ (field D (z t),(e.augmented (z t,0)).2) t from
    (c.dif _ ht).prodMk (by rw [h];exact hasDerivAt_const _ _))

lemma persists {s t} (hs : s∈J) (ht : t∈J) (zero : e.test (z s)=0) : e.test (z t)=0 := by
  let p (u) := (z u,e.test (z u))
  let q (u) := (z u,(0:e.Values))
  have prop (u) (hu : u∈J) : ∀ᶠ v in 𝓝[J] u, p u=q u ↔ p v=q v := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have dp : HasDerivAt p (e.augmented (p u)) u := e.lifted c d a u hu
    have dq : HasDerivAt q (e.augmented (q u)) u := e.trivial c u hu
    by_cases eq : p u=q u
    · obtain ⟨K,U,hU,lip⟩ := (e.smoothness (x:=p u) (c.ok u hu)).exists_lipschitzOnWith
      have ap := dp.continuousAt.eventually (show ∀ᶠ x in 𝓝 (p u), x∈U from hU)
      have b := dq.continuousAt.eventually (show ∀ᶠ x in 𝓝 (q u), x∈U from eq ▸ hU)
      have i : ∀ᶠ v in 𝓝 u, v∈J := c.op.mem_nhds hu
      have r := ODE_solution_unique_of_eventually (v:=fun _ => e.augmented) (s:=fun _ => U)
        (Eventually.of_forall fun _ => lip) ((i.mono (e.lifted c d a)).and ap)
        ((i.mono (e.trivial c)).and b) eq
      exact r.mono fun _ h => iff_of_true eq h
    · have ne := (dp.continuousAt.ne_iff_eventually_ne dq.continuousAt).mp eq
      exact ne.mono fun _ h => iff_of_false eq h
  have eq : p s=q s := Prod.ext rfl zero
  exact congrArg Prod.snd ((c.interval.induction₂ (fun u v => (p u=q u ↔ p v=q v)) prop
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) hs ht).mp eq)
end Equations

theorem propagation (d : Law D) (a : ∀ r, D (sc r)=0) (h : Maintains D I) :
    ∀ ⦃J z⦄, Trail D J z → ∀ ⦃s t⦄, s∈J → t∈J → z s∈Zeros I → z t∈Zeros I := by
  obtain ⟨e⟩ := equations D h
  intro J z c s t hs ht k
  exact (e.vanishing (c.ok t ht)).mpr (e.persists c d a hs ht ((e.vanishing (c.ok s hs)).mp k))


end
end Three.RealPhase.Sway
