import RadialSides

/-! With the conserved quantities left free the six measurements
vary independently. Three translations of the two velocities suffice. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry Restriction

lemma keep_bot {D : Phase → Phase} (d : Law D) : Maintains D ⊥ := by
  intro p h
  rw [Ideal.mem_bot] at h ⊢
  rw [h,d.zero]

lemma base_free (m : Data) : Clear ⊥ side := fun f k => sides_clear m 0 0 f ((bot_le : (⊥:Ideal Phase)≤Full m 0 0) k)

lemma fixed_side (a b) : Still (Flat.shift a b) side := by
  intro e
  rw [side,dif_sq (Flat.shift_law _ _),Flat.position_fixed,dot_zero,mul_zero]

lemma shift_rate (a b) (e) : Flat.shift a b (rate e)=edgeP e ⋆₃ (Flat.shift a b ∘ edgeV e) := by
  rw [rate,dif_dot (Flat.shift_law _ _),Flat.position_fixed,zero_dot,zero_add]

lemma sq_out {P : Ideal Phase} (p : P.IsPrime) (e) : side e∉P := by
  rw [side,←root_square]
  exact fun k => p.ne_top (Ideal.eq_top_of_isUnit_mem P k ((root_unit e).mul (root_unit e)))

lemma single_free (m : Data) (e) : Clear ⊥ (single e) := by
  have z (e) : ∃ a b, Flat.shift a b ∘ edgeV e=edgeP e := by
    cases e with
    | x => exact ⟨Xcol,0,Flat.first _ _⟩
    | y => exact ⟨0,Ycol,Flat.second _ _⟩
    | z =>
      refine ⟨edgeP .z,0,?_⟩
      rw [zvel,dif_add (Flat.shift_law _ _),Flat.first,Flat.second,add_zero]
  obtain ⟨a,b,w⟩ := z e
  exact Three.Radial.moving Ideal.isPrime_bot (base_free m) (Flat.shift_law a b)
    (keep_bot (Flat.shift_law _ _)) (fun _ => derivVec_C _ _) (fixed_side _ _)
    (by rw [shift_rate,w];exact sq_out Ideal.isPrime_bot e)

def residual := (Xcol ⋆₃ Xcol) • Ycol-(Xcol ⋆₃ Ycol) • Xcol

lemma cross_read : Xcol ⋆₃ residual=0 := by rw [residual,dot_sub,dot_mul,dot_mul];ring
lemma tail_read : Ycol ⋆₃ residual=normalXY ⋆₃ normalXY := by
  rw [residual,dot_sub,dot_mul,dot_mul,normalXY,cross_sq,dot_comm Ycol Xcol];ring

lemma normal_out (m : Data) (h) (ℓ) : normalXY ⋆₃ normalXY∉Full m h ℓ := by
  intro b
  obtain ⟨r,a,n⟩ := Shape.triangle m h ℓ
  have j := b _ (Set.mem_image_of_mem _ a)
  rw [map_dot,read_area a.1] at j
  exact (norm_positive n).ne' j

lemma all_free (m : Data) : Clear ⊥ all := by
  have q : (⊥ : Ideal Phase).IsPrime := Ideal.isPrime_bot
  have a := single_free m .x
  have b : Clear ⊥ (cons (rate .y) (single .x)) :=
    Three.Radial.moving q a (Flat.shift_law 0 Ycol)
      (keep_bot (Flat.shift_law _ _)) (fun _ => derivVec_C _ _)
      ((fixed_side _ _).more (by rw [shift_rate,Flat.first,dot_zero]))
      (by rw [shift_rate,Flat.second];exact sq_out q .y)
  apply Three.Radial.moving q b (Flat.shift_law residual 0)
    (keep_bot (Flat.shift_law _ _)) (fun _ => derivVec_C _ _)
  · exact ((fixed_side _ _).more (by rw [shift_rate,Flat.first];exact cross_read)).more
      (by rw [shift_rate,Flat.second,dot_zero])
  rw [shift_rate,zvel,dif_add (Flat.shift_law _ _),Flat.first,Flat.second,add_zero,zcol,
    add_dot,cross_read,zero_add,tail_read]
  exact fun v => normal_out m 0 0 ((bot_le : (⊥:Ideal Phase)≤Full m 0 0) v)

#print axioms all_free
end
end Three.RealPhase.Data.Radial
