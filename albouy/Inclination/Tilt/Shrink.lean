module

public import Tilt.Stable

/-! No differential-field generation assumption is needed in the exclusion. -/
@[expose] public section
noncomputable section
namespace Tilt
open IntermediateField
variable {F : Type} [Field F] [Algebra ℝ F] {D : Derivation ℤ F F}
  {R w : F} {K : ℝ} {i j k : Edge F} {L : IntermediateField ℝ F}

def shrink (h : ∀ x ∈ L, D x ∈ L) : Derivation ℤ L L where
  toFun x := ⟨D x, h _ x.property⟩
  map_add' _ _ := Subtype.ext (map_add D _ _)
  map_smul' _ _ := Subtype.ext (map_zsmul D _ _)
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' _ _ := Subtype.ext (D.leibniz _ _)

@[simp] theorem coe_shrink (h : ∀ x ∈ L, D x ∈ L) (x : L) :
    (↑(shrink h x) : F) = D ↑x := rfl

def Edge.lift (hi : i.belongs L.toSubfield) : Edge L :=
  ⟨⟨_,hi.1⟩,⟨_,hi.2.1⟩,⟨_,hi.2.2⟩,i.L,i.μ⟩

theorem Turning.lift (t : Turning D R i) (h : ∀ x ∈ L, D x ∈ L)
    (r : R ∈ L) (hi : i.belongs L.toSubfield) :
    Turning (shrink h) (⟨R,r⟩ : L) (Edge.lift hi) :=
  ⟨Subtype.ext t.dA,Subtype.ext t.dB,Subtype.ext t.norm,t.pos,t.mass,
    fun e => t.nz (congrArg Subtype.val e),Subtype.ext t.sq⟩

theorem Pair.lift (t : Pair i j) (hi : i.belongs L.toSubfield) (hj : j.belongs L.toSubfield) :
    Pair (Edge.lift hi) (Edge.lift hj) := by
  obtain ⟨a,na,ha⟩ := t.dot
  obtain ⟨b,nb,hb⟩ := t.det
  exact ⟨⟨a,na,Subtype.ext ha⟩,⟨b,nb,Subtype.ext hb⟩,t.mono⟩

theorem Motion.lift (t : Motion D R w K i j k) (h : ∀ x ∈ L, D x ∈ L)
    (r : R ∈ L) (u : w ∈ L)
    (hi : i.belongs L.toSubfield) (hj : j.belongs L.toSubfield) (hk : k.belongs L.toSubfield) :
    Motion (shrink h) (⟨R,r⟩ : L) ⟨w,u⟩ K (Edge.lift hi) (Edge.lift hj) (Edge.lift hk) := by
  refine ⟨?_,t.first.lift h r hi,t.second.lift h r hj,t.third.lift h r hk,
    t.left.lift hi hj,t.right.lift hi hk,t.other.lift hj hk,Subtype.ext t.sa,Subtype.ext t.sb⟩
  exact ⟨fun a => Subtype.ext (t.law.kill a), t.law.high,
    fun e => t.law.nz (congrArg Subtype.val e),fun e => t.law.wn (congrArg Subtype.val e),
    fun e => t.law.diff (congrArg Subtype.val e),Subtype.ext t.law.spin,
    Subtype.ext t.law.curve,Subtype.ext t.law.size⟩

theorem generated {L : IntermediateField ℝ F} {r u : L} {x y z : Edge L}
    (g : ∀ t, t ∈ Seed R w i j k → ∃ v ∈ Seed r u x y z, (v : F) = t)
    (l : L ≤ adjoin ℝ (Seed R w i j k)) : Spans r u x y z := by
  intro H re h v
  let W := H.map L.val.toRingHom
  have a : Seed R w i j k ⊆ W := by
    intro b hb
    obtain ⟨q,hq,eq⟩ := g b hb
    exact ⟨q,h hq,eq⟩
  have c (t : F) (et : t ∈ adjoin ℝ (Seed R w i j k)) : t ∈ W := by
    induction et using adjoin_induction with
    | mem _ hx => exact a hx
    | algebraMap b => exact ⟨_,re b,rfl⟩
    | add _ _ _ _ hx hy => exact W.add_mem hx hy
    | mul _ _ _ _ hx hy => exact W.mul_mem hx hy
    | inv _ _ hx => exact W.inv_mem hx
  obtain ⟨t,ht,e⟩ := c _ (l v.property)
  rwa [← (Subtype.ext e : t = v)]

omit [Field F] [Algebra ℝ F] in
theorem seed_mem {x : F} : x ∈ Seed R w i j k ↔
    x = R ∨ x = w ∨ x = i.A ∨ x = i.B ∨ x = i.d ∨ x = j.A ∨ x = j.B ∨ x = j.d ∨
    x = k.A ∨ x = k.B ∨ x = k.d := Iff.rfl

theorem Motion.absolute (m : Motion D R w K i j k) (hd : D i.d ≠ 0) : False := by
  let L := adjoin ℝ (Seed R w i j k)
  have h : Seed R w i j k ⊆ L := subset_adjoin _ _
  simp only [Seed,Set.insert_subset_iff,Set.singleton_subset_iff] at h
  obtain ⟨r,u,ai,bi,di,aj,bj,dj,ak,bk,dk⟩ := h
  have hi : i.belongs L.toSubfield := ⟨ai,bi,di⟩
  have hj : j.belongs L.toSubfield := ⟨aj,bj,dj⟩
  have hk : k.belongs L.toSubfield := ⟨ak,bk,dk⟩
  apply (m.lift m.closed r u hi hj hk).exclusion _ (fun e => hd (congrArg Subtype.val e))
  apply generated (R:=R) (w:=w) (i:=i) (j:=j) (k:=k) _ le_rfl
  intro t ht
  refine ⟨⟨t,subset_adjoin _ _ ht⟩,?_,rfl⟩
  apply seed_mem.mpr
  simp only [Edge.lift,Subtype.mk.injEq]
  exact seed_mem.mp ht

end Tilt
