import FastHeadWitness

/-! Cancel a nonvanishing polynomial on the first level, then restore arbitrary states. -/
namespace Three.FastHead
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid MvPolynomial
variable {m : Data} {n : ℕ} {b : Fin (n+1) → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {x : ℝ → Block n} {F G P Q : Code (n+1)} {l r d : ℝ}
variable {z : Snapshot} {t : ℝ}

theorem total (H : Region m S) (a : Separate S F G) {p : Block n}
    (h : On S p) (g : FastGrid.head p G ∉ equationsOf S)
    {c : ℝ} (k : FastGrid.head p F - sc c * FastGrid.head p G ∈ equationsOf S) :
    ∀ w, On S w → value w F = c * value w G := by
  have y (q : Block n) (v : On S q) :
      FastGrid.head q F - sc c * FastGrid.head q G ∈ equationsOf S := by
    refine Or.resolve_left ?_ g
    apply H.prime.mem_or_mem
    rintro _ ⟨z,i,rfl⟩
    have e := H.valid _ i
    have b := k _ ⟨z,i,rfl⟩
    rw [map_sub,map_mul,read_scalar e,head_read e,head_read e,sub_eq_zero] at b
    rw [map_mul,map_sub,map_mul,read_scalar e,head_read e,head_read e,head_read e]
    have d := a z i q p v h
    rw [b] at d
    linear_combination d
  intro w u
  have e := H.valid _ (u 0)
  have i := y (Fin.tail w) (fun j => u j.succ) _ ⟨w 0,u 0,rfl⟩
  rw [map_sub,map_mul,read_scalar e,head_read e,head_read e,Fin.cons_self_tail,sub_eq_zero] at i
  exact i

end
end Three.FastHead
