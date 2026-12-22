import WindowRecurrence

/-! Before the leading coefficient vanishes, a finite initial jet suffices. -/
namespace Three.Window
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Trace
variable {A B : Type} [CommRing A] [Field B] {D : A → A} {ψ : A →+* B} {J : Ideal A}
  {ι σ : Type} [Fintype ι] [Fintype σ] {n s : ℕ} {f x : A}


variable {a : Fin (n+1) → A} {k : Fin (n+1)}

lemma leading (d : Law D) (ok : ψ (a k)≠0) (high : ∀ j, k<j → a j=0)
    (h : op D a f∈core d (RingHom.ker ψ)) (u : quiet D ψ (s+k.val) f) :
    jet D ψ (s+k.val) f=0 := by
  have t : ψ (D^[s] (op D a f))=0 := h s
  rw [op,sum_iter d,map_sum,Finset.sum_eq_single k] at t
  · have b : quiet D ψ s (D^[k.val] f) := by
      intro j v
      unfold jet
      rw [←Function.iterate_add_apply]
      exact u (j+k.val) (by omega)
    change jet D ψ s (a k*D^[k.val] f)=0 at t
    rw [jet_product d b] at t
    have e := (mul_eq_zero.mp t).resolve_left ok
    unfold jet at e ⊢
    rwa [Function.iterate_add_apply]
  · intro j _ z
    rcases lt_or_gt_of_ne z with v|v
    · have b : quiet D ψ s (D^[j.val] f) := by
        intro i w
        unfold jet
        rw [←Function.iterate_add_apply]
        exact u (i+j.val) (by omega)
      change jet D ψ s (a j*D^[j.val] f)=0
      rw [jet_product d b]
      unfold jet
      rw [←Function.iterate_add_apply]
      exact mul_eq_zero_of_right _ (u (s+j.val) (by omega))
    rw [high j v,zero_mul,Function.iterate_fixed d.zero,map_zero]
  · exact fun z => (z (Finset.mem_univ k)).elim

theorem infer (d : Law D) (ok : ψ (a k)≠0) (high : ∀ j, k<j → a j=0)
    (h : op D a f∈core d (RingHom.ker ψ)) (u : quiet D ψ n f) :
    f∈core d (RingHom.ker ψ) := by
  intro j
  change jet D ψ j f=0
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases v : j<k.val
    · exact u j (by omega)
    have e : j=j-k.val+k.val := by omega
    rw [e]
    exact leading d ok high h (fun i w => ih i (by omega))

end
end Three.Window
