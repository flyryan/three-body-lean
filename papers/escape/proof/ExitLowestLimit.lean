import ExitInitialFinal

/-! Continuity of a cleared test along an arbitrary converging family. -/
namespace Three.ExitLowest
noncomputable section
open Polynomial ExitPartial ExitRank Filter Topology ExitInitial
variable {a b c L Y : Edge → ℝ} {s e t r x : ℝ} {f : MvPolynomial Edge ℝ} {F B : Polynomial Form} {d n : ℕ} {α β : ℝ}


variable {ι : Type} {l : Filter ι} {u t₁ : ι → ℝ} {W : ι → Edge→ℝ}

lemma form_limit (p : Tendsto u l (𝓝 s)) (q : ∀ i,Tendsto (fun y=>W y i) l (𝓝 (L i)))
    (g : Form) :
    Tendsto (fun y=>value (RingHom.id ℝ) (u y) (W y) g) l (𝓝 (value (RingHom.id ℝ) s L g)) := by
  induction g using MvPolynomial.induction_on with
  | C x =>
    simp only [ExitPartial.const]
    exact tendsto_const_nhds
  | add g h r t => simp only [map_add]; exact r.add t
  | mul_X g i r =>
    cases i with
    | none => simp only [map_mul,at_time]; exact r.mul p
    | some i => simp only [map_mul,coord]; exact r.mul (q i)

lemma test_limit (p : Tendsto u l (𝓝 s)) (q : ∀ i,Tendsto (fun y=>W y i) l (𝓝 (L i)))
    (r : Tendsto t₁ l (𝓝 t)) (B : Polynomial Form) :
    Tendsto (fun y=>test (u y) (W y) (t₁ y) B) l (𝓝 (test s L t B)) := by
  induction B using Polynomial.induction_on' with
  | add g h m n => simp only [map_add]; exact m.add n
  | monomial n f =>
    rw [←C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,scalar,var]
    exact (form_limit p q _).mul (r.pow n)

theorem first {Y₁ : ℝ→Edge→ℝ} (h : Initial a b c f B d n)
    (l : ∀ j,Tendsto (fun t=>Y₁ t j) (𝓝[>] (0:ℝ)) (𝓝 (L j)))
    (m : ∀ᶠ t in 𝓝[>] (0:ℝ), MvPolynomial.eval (query a b c s (Y₁ t) t) f=0) :
    value (RingHom.id ℝ) s L (B.coeff 0)=0 := by
  have e:=test_limit (u:=fun _=>s) tendsto_const_nhds l
    (tendsto_id.mono_left nhdsWithin_le_nhds) B
  rw [←test_zero]
  apply tendsto_nhds_unique_of_eventuallyEq e tendsto_const_nhds
  filter_upwards [m,self_mem_nhdsWithin] with t ht ht'
  exact ExitInitial.zero h (ne_of_gt ht') ht

end
end Three.ExitLowest
