import Observable

/-! At a regular real point the physical value of the energy selects
exactly one sheet of the algebraic distance cover. -/
namespace Three.RealPhase.Data
noncomputable section
variable {F : Type} [CommRing F] [IsDomain F] {η : ℝ →+* F}
lemma positive_sum {f : Edge → ℝ} {g : Edge → F} (p : ∀ e, 0<f e)
    (t : ∀ e, g e=η (f e) ∨ g e= -η (f e))
    (s : g .x+g .y+g .z=η (f .x)+η (f .y)+η (f .z)) : ∀ e, g e=η (f e) := by
  have u (e) : ∃ v : ℝ, v≤f e ∧ g e=η v := by
    rcases t e with k|k
    · exact ⟨_,le_rfl,k⟩
    exact ⟨-f e,neg_le_self (p e).le,by rw [map_neg,k]⟩
  choose v le hv using u
  have a : v .x+v .y+v .z=f .x+f .y+f .z := by
    apply η.injective
    rw [map_add,map_add,←hv,←hv,←hv,map_add,map_add,s]
  intro e
  rw [hv,show v e=f e by cases e <;> linarith [le .x,le .y,le .z]]

variable {m : Data} {r : Snapshot} {ψ : Phase →+* F}
theorem energy_selects (ok : m.Valid r)
    (same : ∀ p, ψ (cartIn p)=η (observe (relative r) (cartIn p)))
    (h : ψ m.H=η (observe (relative r) m.H)) :
    ψ=η.comp (observe (relative r)) := by
  let φ := η.comp (observe (relative r))
  have agr (p) : ψ (cartIn p)=φ (cartIn p) := same p
  have H : ψ m.H=φ m.H := h
  obtain ⟨u,ku⟩ := m.T_plain
  rw [Data.H,map_sub,map_sub,←ku,agr,sub_right_inj] at H
  rw [m.U_sum,map_add,map_add,map_add,map_add] at H
  have signs (e) := m.signed_grav agr e
  have g (e) : ψ (m.grav e)=φ (m.grav e) := positive_sum
    (η:=η) (g:=fun i => ψ (m.grav i)) (m.grav_pos ok) signs H e
  have root (e) : ψ (rootVar e)=φ (rootVar e) := by
    have n : φ (m.grav e)≠0 := (map_ne_zero_iff η η.injective).mpr (m.grav_pos ok e).ne'
    apply mul_left_cancel₀ n
    rw [←g,←map_mul,m.grav_mul,←cart_c,agr,g,←map_mul,m.grav_mul,cart_c]
  exact whole_ext (fun a => by rw [←cart_c];exact agr _)
    (fun i => by rw [←cart_q];exact agr _) (fun i => by rw [←cart_v];exact agr _) root

#print axioms energy_selects
end
end Three.RealPhase.Data
