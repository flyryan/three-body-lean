import ApsisDiskData

/-! The conjugate reading has strictly positive hyperbolic excess, so a disk test rejects it. -/
namespace Three.ApsisDisk
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisView ApsisImage
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {E E' : Set (V ℝ)}


lemma energy (f : ApsisView.Frame m k H a B S) (h : r∈S) (q : ℝ) :
    ApsisView.read q H r ⋆₃ ApsisView.read q H r =
      q^2+LineKepler.energy q r*(H ⋆₃ H) := by
  have y : LineKepler.moment r=H:=f.momentum _ h
  rw [←y]
  exact ApsisEnergy.norm (f.physical _ h) q

lemma outside (f : ApsisView.Frame m k H a B S) (h : r∈S) :
    k^2<ApsisView.read (-k) H r ⋆₃ ApsisView.read (-k) H r := by
  rw [energy f h,neg_sq]
  have y : 0<LineKepler.radius r:=ApsisSheet.size_pos f.moving (f.momentum _ h)
  have t : 0<LineKepler.energy (-k) r:=by
    apply sub_pos.mpr
    exact lt_of_lt_of_le (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos f.attractive)) y)
      (RealPhase.sq_nonneg _)
  exact lt_add_of_pos_right _ (mul_pos t (Umbilic.pos f.moving))

theorem converse (f : ApsisView.Frame m k H a B S) (d : disk k H E) :
    LineComplete.polynomial m (select k H S E) := by
  let T:=select k H S E
  have u : T⊆S:=fun _ h=>h.1
  have v : ∀ b∈T,m.Valid b:=fun b h=>f.physical b (u h)
  apply (PhaseWhole.equations v).mpr
  intro r h z
  have y : r∈S:=(PhaseWhole.equations f.physical).mp (ApsisView.polynomial f) _ h
    (fun p j=>z p (cart_iff.mpr fun b t=>cart_iff.mp j _ (u t)))
  refine ⟨y,?_⟩
  exact (ApsisPair.either d.1 h z v (realizes f d).subset).resolve_right
    fun w=>(outside f y).not_ge (d.2 _ w).2

end
end Three.ApsisDisk
