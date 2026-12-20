import LevelResult

/-! Bookkeeping for the three symmetries. Track both the ambient
prime chain and its contraction to the angular variables. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial Symmetry

abbrev Angles := MvPolynomial (Fin 3) ℝ
def specializeAngle (ℓ : V ℝ) : Set Angles := Set.range (fun i => X i-C (ℓ i))

variable {m : Data} {P J U W : Ideal Phase} {ℓ : V ℝ} {n k : ℕ}

lemma modAngle (ℓ : V ℝ) (F : Angles) : F-C (eval ℓ F)∈Ideal.span (specializeAngle ℓ) := by
  let B := Ideal.span (specializeAngle ℓ)
  let π := Ideal.Quotient.mk B
  have e : π=(π.comp C).comp (eval ℓ) := by
    apply MvPolynomial.ringHom_ext
    · intro r;rw [RingHom.comp_apply,eval_C];rfl
    · intro i
      rw [RingHom.comp_apply,eval_X,RingHom.comp_apply]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i,rfl⟩)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun e F)

lemma angle_eval {F : Angles} (a : ∀ i, m.L i-sc (ℓ i)∈P) :
    m.byAngle F-sc (eval ℓ F)∈P := by
  have l : Ideal.span (specializeAngle ℓ)≤P.comap m.byAngle := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change m.byAngle (X i-C (ℓ i))∈P
    rw [map_sub,byAngle,eval₂Hom_X',eval₂Hom_C];exact a i
  have v : m.byAngle (F-C (eval ℓ F))∈P := l (modAngle ℓ F)
  rwa [map_sub,byAngle,eval₂Hom_C] at v

lemma angle_rank (p : P.IsPrime) (a : ∀ i, m.L i-sc (ℓ i)∈P) :
    (P.comap m.byAngle).height≤3 := by
  have e : P.comap m.byAngle=Ideal.span (specializeAngle ℓ) := by
    apply le_antisymm
    · intro F h
      have u : m.byAngle F∈P := h
      have v : sc (eval ℓ F)∈P := by simpa using P.sub_mem u (angle_eval (F:=F) a)
      have z : eval ℓ F=0 := Classical.byContradiction (fun n => scalar_out p n v)
      simpa [z] using modAngle ℓ F
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change m.byAngle (X i-C (ℓ i))∈P
      rw [map_sub,byAngle,eval₂Hom_X',eval₂Hom_C];exact a i
  have t : P.comap m.byAngle∈(Ideal.span (specializeAngle ℓ)).minimalPrimes := by
    rw [←e]
    exact ⟨⟨Ideal.comap_isPrime _ _,le_rfl⟩,fun _ i _ => i.2⟩
  apply le_trans (Ideal.height_le_encard_of_mem_minimalPrimes_span t)
  rw [specializeAngle,←Set.image_univ]
  exact le_trans (Set.encard_image_le _ _) (by simp)

structure Stage (m : Data) (P J U W : Ideal Phase) (k n : ℕ) : Prop where
  prime : U.IsPrime
  base : W.IsPrime
  sub : W≤U
  height : U.height+↑k≤P.height
  angle : (U.comap m.byAngle).height≤↑n
  strict : J<P → W<U
  stable : m.Invariant P → m.Invariant U

lemma start (p : P.IsPrime) (j : J.IsPrime) (l : J≤P) (a : ∀ i, m.L i-sc (ℓ i)∈J) :
    m.Stage P J P J 0 3 :=
  ⟨p,j,l,by simp,by simpa using angle_rank p (fun i => l (a i)),id,id⟩

lemma Stage.step (e : m.Stage P J U W k (n+1)) {D} (d : m.Change D)
    (t : Transverse D W) {g} (a : g∈W) (b : D g∉U) (v : g∈m.byAngle.range) :
    m.Stage P J (core d.law U) (core d.law W) (k+1) n := by
  have u := e.prime
  have c := core_prime sc d.law e.prime
  refine ⟨c,core_prime sc d.law e.base,core_mono _ e.sub,?_,?_,
    fun l => Symmetry.strict sc d.law e.base (e.strict l) t,?_⟩
  · have r := Ideal.height_add_one_le_of_lt_of_isPrime (proper_core d.law (e.sub a) b)
    rw [Nat.cast_add,Nat.cast_one,add_comm (k:ℕ∞),←add_assoc]
    exact le_trans (add_le_add_left r _) e.height
  · have cp := Ideal.comap_isPrime m.byAngle U
    have r : (core d.law U).comap m.byAngle<U.comap m.byAngle := by
      refine lt_of_le_not_ge (Ideal.comap_mono (core_le d.law U)) ?_
      obtain ⟨F,rfl⟩ := v
      intro g
      have z : m.byAngle F∈core d.law U := g (show F∈U.comap m.byAngle from e.sub a)
      exact b (z 1)
    have h := Ideal.height_le_iff.mp e.angle _ (Ideal.comap_isPrime _ _) r
    rw [Nat.cast_add,Nat.cast_one] at h
    exact (ENat.lt_add_one_iff (by simp)).mp h
  · obtain ⟨x,z⟩ := d.bracket
    exact fun q => preserve d.law (e.stable q) z

lemma Stage.no_angle (e : m.Stage P J U W k 0) {F : Angles} (v : m.byAngle F∈U) : F=0 := by
  have := e.prime
  have := Ideal.comap_isPrime m.byAngle U
  have g : U.comap m.byAngle=⊥ := Ideal.height_eq_zero_iff_eq_bot.mp
    (le_antisymm (by simpa using e.angle) bot_le)
  exact Ideal.mem_bot.mp (g ▸ (show F∈U.comap m.byAngle from v) : F∈(⊥:Ideal Angles))

#print axioms Stage.step
end
end Three.RealPhase.Data
