import UmbilicMirror

/-! A third nonzero projected force would force all three distances
to scale together at a fixed size. -/
namespace Three.Umbilic
noncomputable section
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {c : ℝ →+* E} {m : Model E} {i j k : I} {D F Z : E → E} {a n w : V E} {b : E}

namespace Model.Geometry

lemma normal_force (g : m.Geometry c) (p : m.Positive) (f : m.Motion c F)
    (s : Sheet c F Z m.x m.v w n) (u : Affine c m.x n a 0)
    (z : a ⋆₃ m.x=0) : a ⋆₃ m.g=0 := by
  have k := g.contract f s u
  rw [u.normal,zero_smul,add_zero,Model.N,total,z] at k
  apply mul_left_cancel₀ p.rho.ne'
  rw [Model.g,total,dot_add,dot_add,dot_mul,dot_mul,dot_mul]
  simp only [zero_mul,zero_div,sub_zero,mul_zero] at k
  linear_combination -k

lemma remaining (g : m.Geometry c) (p : m.Positive) (s : Slice c m D a)
    (h : j≠i) (t : k≠i) (l : k≠j) (y : D (m.r i)≠0)
    (b₀ : a ⋆₃ m.g=0) (e : m.p i ⋆₃ m.x=m.p j ⋆₃ m.x) :
    a ⋆₃ m.p k=0 := by
  let b := D (m.r i)/m.r i
  have q : D (m.r i)=b*m.r i := (div_mul_cancel₀ _ (p.length _).ne').symm
  have q' := g.same p s.dir q e
  have t₀ := (g.rate_f p s.dir _).mp q
  have t₁ := (g.rate_f p s.dir _).mp q'
  have k₀ := b₀
  have k₁ := congrArg D b₀
  rw [dif_dot s.dir.law,s.fixed,zero_dot,zero_add,s.dir.law.zero,g.dg s.dir] at k₁
  simp only [Model.g,total,dot_add,dot_mul] at k₀ k₁
  change total (fun i => m.f i*(a ⋆₃ m.p i))=0 at k₀
  rw [permute _ h t l] at k₀
  change total (fun i => D (m.f i)*(a ⋆₃ m.p i))=0 at k₁
  rw [permute _ h t l,t₀,t₁] at k₁
  have x : (D (m.f k)- -(3*b)*m.f k)*(a ⋆₃ m.p k)=0 := by
    linear_combination k₁ + (3*b)*k₀
  by_contra n
  have q'' := (g.rate_f p s.dir k).mpr (sub_eq_zero.mp ((mul_eq_zero.mp x).resolve_right n))
  have m₀ : b=0 := by
    apply g.no_scale p s.dir s.size
    intro r
    rcases three_only h t l r with rfl|rfl|rfl
    · exact q
    · exact q'
    exact q''
  exact y (by rw [q,m₀,zero_mul])
end Model.Geometry
end
end Three.Umbilic
