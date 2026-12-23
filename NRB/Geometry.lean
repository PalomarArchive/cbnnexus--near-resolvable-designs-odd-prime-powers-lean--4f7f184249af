module
public import NRB.Counting

/-!
We work with actual vectors. The two signs of a nonzero vector are counted
separately. No choice of coordinates on the space is needed in this file.
-/
@[expose] public section
noncomputable section
namespace NRB
open Finset
open scoped Classical

structure Scheme (F V P : Type) [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [Fintype P] where
  dim : Fintype.card V = Fintype.card F ^ 4
  players : Fintype.card P = Fintype.card F ^ 2 + 1
  B : V →ₗ[F] V →ₗ[F] F
  symm : ∀ u v, B u v = B v u
  p : P → V
  null : ∀ x, B (p x) (p x) = 0
  apart : ∀ x y, x ≠ y → B (p x) (p y) ≠ 0
  anis : ∀ x y, x ≠ y → ∀ v, B (p x) v = 0 → B (p y) v = 0 → B v v = 0 → v = 0
  c : F
  nz : c ≠ 0
  z : P × F → V
  level : ∀ i, B (z i) (z i) = c
  through : ∀ i, B (p i.1) (z i) = 0
  pencil : ∀ r t, z (r,t) = z (r,0) + t • p r
  tag : P × F → Bool
  separate : ∀ i j, tag i = tag j → z i = z j ∨ z i = -z j → i = j

namespace Scheme
variable {F V P : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [Fintype P] (s : Scheme F V P)

def slice (x y : P) (z : V) (a b d : F) : Finset V :=
  univ.filter fun u => s.B (s.p x) u = a ∧ s.B (s.p y) u = b ∧ s.B z u = d

@[simp] lemma mem_slice {x y : P} {z u : V} {a b d : F} :
    u ∈ s.slice x y z a b d ↔
    s.B (s.p x) u = a ∧ s.B (s.p y) u = b ∧ s.B z u = d := by simp [slice]

/-- Three independent pairings leave at most q possibilities.
Translates along the three vectors are disjoint. -/
lemma slice_bound {x y : P} (h : x ≠ y) {z : V}
    (hx : s.B (s.p x) z = 0) (hy : s.B (s.p y) z = 0) (hz : s.B z z = s.c)
    (a b d : F) : (s.slice x y z a b d).card ≤ Fintype.card F := by
  let f : ↥(s.slice x y z a b d) × F × F × F → V :=
    fun ⟨u,i,j,k⟩ => u.val + i • s.p x + j • s.p y + k • z
  have inj : Function.Injective f := by
    rintro ⟨u,i,j,k⟩ ⟨v,l,m,n⟩ e
    obtain ⟨ux,uy,uz⟩ := s.mem_slice.mp u.property
    obtain ⟨vx,vy,vz⟩ := s.mem_slice.mp v.property
    dsimp [f] at e
    have ex := congrArg (s.B (s.p x)) e
    have ey := congrArg (s.B (s.p y)) e
    have ez := congrArg (s.B z) e
    simp [ux,vx,hx,s.null] at ex
    simp [uy,vy,hy,s.null] at ey
    simp [uz,vz,s.symm z (s.p x),s.symm z (s.p y),hx,hy,hz] at ez
    have : j = m := ex.resolve_right (s.apart x y h)
    have : i = l := ey.resolve_right (s.apart y x h.symm)
    have : k = n := ez.resolve_right s.nz
    subst m l n
    simp at e
    exact Prod.ext e rfl
  have le := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod, Fintype.card_coe, s.dim] at le
  rw [show Fintype.card F ^ 4 = Fintype.card F *
      (Fintype.card F * (Fintype.card F * Fintype.card F)) by ring] at le
  exact Nat.le_of_mul_le_mul_right le (by positivity)

def block (i : P × F) := univ.filter fun x => x ≠ i.1 ∧ s.B (s.p x) (s.z i) = 0

@[simp] lemma mem_block {x : P} {i : P × F} :
    x ∈ s.block i ↔ x ≠ i.1 ∧ s.B (s.p x) (s.z i) = 0 := by simp [block]

lemma once (r x : P) (h : x ≠ r) : ∃! t, x ∈ s.block (r,t) := by
  have hn := s.apart x r h
  have iff (t : F) : x ∈ s.block (r,t) ↔ t = -s.B (s.p x) (s.z (r,0)) / s.B (s.p x) (s.p r) := by
    rw [s.mem_block, s.pencil r t, map_add, map_smul, smul_eq_mul, eq_div_iff hn]
    rw [and_iff_right h]
    rw [add_comm, ← eq_neg_iff_add_eq_zero]
  simp_rw [iff]
  exact existsUnique_eq

/-- Normalize at x, then remove the y pairing along x.
Two isotropic points with equal projections have zero mutual pairing. -/
def proj (x y w : P) : V :=
  let u := (s.B (s.p x) (s.p w))⁻¹ • s.p w
  u - (s.B (s.p y) u / s.B (s.p y) (s.p x)) • s.p x

lemma projected {x y w : P} {z : V} (h : x ≠ y) (hw : x ≠ w)
    (hx : s.B (s.p x) z = 0) (_hy : s.B (s.p y) z = 0) (hz : s.B (s.p w) z = 0) :
    s.proj x y w ∈ s.slice x y z 1 0 0 := by
  rw [mem_slice]
  simp [proj, s.null, s.apart x w hw, s.apart y x h.symm, s.symm z (s.p x),
    s.symm z (s.p w), hx, hz]

variable [char : NeZero (2 : F)]
include char

lemma proj_inj {x y w v : P} (hw : x ≠ w) (hv : x ≠ v)
    (e : s.proj x y w = s.proj x y v) : w = v := by
  let f (a : P) := (s.B (s.p x) (s.p a))⁻¹ • s.p a
  let g (a : P) := s.B (s.p y) (f a) / s.B (s.p y) (s.p x)
  change f w - g w • s.p x = f v - g v • s.p x at e
  have h1 := congrArg (s.B (f w)) e
  have h2 := congrArg (s.B (f v)) e
  have null (a : P) : s.B (f a) (f a) = 0 := by simp [f,s.null]
  have one (a : P) (ha : x ≠ a) : s.B (f a) (s.p x) = 1 := by
    rw [s.symm]; simp [f, s.apart x a ha]
  simp only [map_sub, map_smul, smul_eq_mul, null, one w hw, one v hv,
    s.symm (f v) (f w)] at h1 h2
  have eq : s.B (f w) (f v) = 0 := by
    have hh : (2:F) * s.B (f w) (f v) = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.mp hh).resolve_left (NeZero.ne _)
  by_contra ne
  simp [f, s.apart x w hw, s.apart x v hv, s.apart w v ne] at eq

lemma block_bound (i : P × F) : (s.block i).card ≤ Fintype.card F := by
  rcases (s.block i).eq_empty_or_nonempty with he|⟨y,hy⟩
  · simp [he]
  obtain ⟨hne,hz⟩ := s.mem_block.mp hy
  refine le_trans (card_le_card_of_injOn (s.proj i.1 y) ?_ ?_)
    (s.slice_bound hne.symm (s.through i) hz (s.level i) 1 0 0)
  · intro w hw
    exact s.projected hne.symm (s.mem_block.mp hw).1.symm (s.through i) hz (s.mem_block.mp hw).2
  · intro w hw v hv e
    exact s.proj_inj (s.mem_block.mp hw).1.symm (s.mem_block.mp hv).1.symm e

def circle (x y : P) := univ.filter fun u =>
  s.B (s.p x) u = 0 ∧ s.B (s.p y) u = 0 ∧ s.B u u = s.c

omit char in
@[simp] lemma mem_circle {x y : P} {u : V} : u ∈ s.circle x y ↔
    s.B (s.p x) u = 0 ∧ s.B (s.p y) u = 0 ∧ s.B u u = s.c := by simp [circle]

/-- Stereographic projection from z bounds the number of vectors at the
specified level orthogonal to two players. -/
lemma circle_bound {x y : P} (h : x ≠ y) : (s.circle x y).card ≤ Fintype.card F + 1 := by
  rcases (s.circle x y).eq_empty_or_nonempty with he|⟨z,hz⟩
  · simp [he]
  obtain ⟨zx,zy,zz⟩ := s.mem_circle.mp hz
  let d (v : V) := s.B z (v - z)
  let f (v : V) := (d v)⁻¹ • (v - z)
  have data (v : V) (hv : v ∈ (s.circle x y).erase z) :
      d v ≠ 0 ∧ f v ∈ s.slice x y z 0 0 1 ∧ s.B (f v) (f v) = -2 / d v := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hv
    obtain ⟨vx,vy,vv⟩ := s.mem_circle.mp mem
    have ax : s.B (s.p x) (v-z) = 0 := by simp [vx,zx]
    have ay : s.B (s.p y) (v-z) = 0 := by simp [vy,zy]
    have q : s.B (v-z) (v-z) = -2 * d v := by
      simp only [d, map_sub, LinearMap.sub_apply, vv, zz, s.symm v z]
      ring
    have dn : d v ≠ 0 := by
      intro e
      exact ne (sub_eq_zero.mp (s.anis x y h _ ax ay (by rw [q,e,mul_zero])))
    refine ⟨dn, ?_, ?_⟩
    · rw [mem_slice]
      simp only [f, map_smul, smul_eq_mul, ax, ay, mul_zero]
      exact ⟨trivial,trivial,inv_mul_cancel₀ dn⟩
    · simp only [f,map_smul,LinearMap.smul_apply,smul_eq_mul,q]
      field_simp
  have inj : Set.InjOn f ↑((s.circle x y).erase z) := by
    intro u hu v hv e
    obtain ⟨un,_,uq⟩ := data u hu
    obtain ⟨vn,_,vq⟩ := data v hv
    rw [e,vq] at uq
    have de : d u = d v := mul_left_cancel₀ (neg_ne_zero.mpr (NeZero.ne (2:F)))
      ((div_eq_div_iff vn un).mp uq)
    unfold f at e
    rw [de] at e
    have he := congrArg (fun w : V => d v • w) e
    simpa [smul_smul,vn] using he
  have le := (card_le_card_of_injOn f (fun v hv => (data v hv).2.1) inj).trans
    (s.slice_bound h zx zy zz 0 0 1)
  rw [card_erase_of_mem hz] at le
  omega

/-- Count both signs of each normal. The tag distinguishes any two
occurrences of the same plane. -/
lemma before_deletion {x y : P} (h : x ≠ y) :
    (univ.filter fun i => s.z i ∈ s.circle x y).card ≤ Fintype.card F + 1 := by
  let A := univ.filter fun i => s.z i ∈ s.circle x y
  let f : (P × F) × Bool → V × Bool := fun ⟨i,b⟩ => (if b then s.z i else -s.z i, s.tag i)
  have nz (i : P × F) : s.z i ≠ -s.z i := by
    intro he
    have hv := congrArg (s.B (s.z i)) he
    rw [map_neg,s.level] at hv
    exact s.nz ((mul_eq_zero.mp (show (2:F) * s.c = 0 by linear_combination hv)).resolve_left
      (NeZero.ne _))
  have inj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,d⟩ e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have hij : i = j := by
      apply s.separate i j e2
      cases b <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at e1
      · exact .inl (neg_injective e1)
      · exact .inr (neg_eq_iff_eq_neg.mp e1)
      · exact .inr e1
      · exact .inl e1
    subst j
    cases b <;> cases d
    · rfl
    · exact ((nz i).symm e1).elim
    · exact (nz i e1).elim
    · rfl
  have maps : Set.MapsTo f ↑(A ×ˢ (univ : Finset Bool))
      ↑(s.circle x y ×ˢ (univ : Finset Bool)) := by
    rintro ⟨i,b⟩ hi
    have hm := (mem_filter.mp (mem_product.mp hi).1).2
    cases b <;> simp [f, mem_circle] at hm ⊢ <;> exact hm
  have le := card_le_card_of_injOn f maps inj.injOn
  simp only [card_product, card_univ, Fintype.card_bool] at le
  exact (Nat.le_of_mul_le_mul_right le (by decide)).trans (s.circle_bound h)

lemma pair_bound {x y : P} (h : x ≠ y) :
    (univ.filter fun i => x ∈ s.block i ∧ y ∈ s.block i).card ≤ Fintype.card F - 1 := by
  obtain ⟨a,ha,_⟩ := s.once x y h.symm
  obtain ⟨b,hb,_⟩ := s.once y x h
  let S := univ.filter fun i => s.z i ∈ s.circle x y
  have ax : (x,a) ∈ S := mem_filter.mpr ⟨mem_univ _,s.mem_circle.mpr
    ⟨s.through (x,a),(s.mem_block.mp ha).2,s.level _⟩⟩
  have by' : (y,b) ∈ S.erase (x,a) := mem_erase.mpr
    ⟨by simp [h.symm],mem_filter.mpr ⟨mem_univ _,s.mem_circle.mpr
      ⟨(s.mem_block.mp hb).2,s.through (y,b),s.level _⟩⟩⟩
  refine le_trans (card_le_card (t := (S.erase (x,a)).erase (y,b)) ?_) ?_
  · intro i hi
    obtain ⟨hx,hy⟩ := (mem_filter.mp hi).2
    obtain ⟨nx,ux⟩ := s.mem_block.mp hx
    obtain ⟨ny,uy⟩ := s.mem_block.mp hy
    exact mem_erase.mpr ⟨fun e => ny (congrArg Prod.fst e.symm), mem_erase.mpr
      ⟨fun e => nx (congrArg Prod.fst e.symm),mem_filter.mpr
        ⟨mem_univ _,s.mem_circle.mpr ⟨ux,uy,s.level i⟩⟩⟩⟩
  · rw [card_erase_of_mem by', card_erase_of_mem ax]
    have le : S.card ≤ Fintype.card F + 1 := s.before_deletion h
    omega

/-- If two normal vectors are perpendicular to three distinct players,
the second is proportional to the first. -/
lemma proportional {x y w : P} (h : x ≠ y) (hw : x ≠ w) (hne : y ≠ w)
    {z v : V} (xz : s.B (s.p x) z = 0) (yz : s.B (s.p y) z = 0)
    (wz : s.B (s.p w) z = 0) (zz : s.B z z = s.c)
    (xv : s.B (s.p x) v = 0) (yv : s.B (s.p y) v = 0) (wv : s.B (s.p w) v = 0) :
    ∃ a : F, v = a • z := by
  let a := s.B z v / s.c
  let u := v - a • z
  have ux : s.B (s.p x) u = 0 := by simp [u,xv,xz]
  have uy : s.B (s.p y) u = 0 := by simp [u,yv,yz]
  have uw : s.B (s.p w) u = 0 := by simp [u,wv,wz]
  have uz : s.B z u = 0 := by simp [u,a,zz,s.nz]
  refine ⟨a,sub_eq_zero.mp ?_⟩
  change u = 0
  by_contra un
  have uu : s.B u u ≠ 0 := fun e => un (s.anis x y h u ux uy e)
  let H := s.slice x y z 0 0 0
  let f : F → ↥H := fun b => ⟨b • u,s.mem_slice.mpr (by simp [ux,uy,uz])⟩
  have inj : Function.Injective f := by
    intro b c e
    have he := congrArg (fun t : ↥H => s.B u t.val) e
    simp only [f,map_smul,smul_eq_mul] at he
    exact mul_right_cancel₀ uu he
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective _ inj)
      (by rw [Fintype.card_coe]; exact s.slice_bound h xz yz zz 0 0 0)⟩).2
  let l := s.proj x y y - s.proj x y w
  have hl : l ∈ H := by
    obtain ⟨y1,y2,y3⟩ := s.mem_slice.mp (s.projected h h xz yz yz)
    obtain ⟨w1,w2,w3⟩ := s.mem_slice.mp (s.projected h hw xz yz wz)
    exact s.mem_slice.mpr (by simp [l,y1,y2,y3,w1,w2,w3])
  obtain ⟨b,he⟩ := onto ⟨l,hl⟩
  have eb : b • u = l := congrArg Subtype.val he
  have lu : s.B l u = 0 := by simp [l,proj,ux,uy,uw]
  rw [← eb, map_smul, LinearMap.smul_apply, smul_eq_mul] at lu
  have := (mul_eq_zero.mp lu).resolve_right uu
  subst b
  rw [zero_smul] at eb
  exact hne (s.proj_inj h hw (sub_eq_zero.mp eb.symm))

include s in
theorem design (big : 2 < Fintype.card F) :
    ExistsDesign (Fintype.card F ^ 2 + 1) (Fintype.card F) := by
  have bye (r : P) (t : F) : r ∉ s.block (r,t) := by simp
  obtain ⟨sizes,pairs⟩ := fill s.players rfl s.block bye s.once s.block_bound
    (fun _ _ h => s.pair_bound h)
  refine ⟨P,F,inferInstance,inferInstance,s.players,rfl,s.block,?_,sizes,bye,s.once,pairs⟩
  intro i j e
  obtain ⟨x,hx,y,hy,w,hw,hxy,hxw,hyw⟩ :=
    two_lt_card.mp (show 2 < (s.block i).card by rw [sizes]; exact big)
  have hz {a : P} (ha : a ∈ s.block i) := (s.mem_block.mp ha).2
  have hv {a : P} (ha : a ∈ s.block i) := (s.mem_block.mp (e ▸ ha : a ∈ s.block j)).2
  obtain ⟨b,hb⟩ := s.proportional hxy hxw hyw (hz hx) (hz hy) (hz hw)
    (s.level i) (hv hx) (hv hy) (hv hw)
  have same : i.1 = j.1 := by
    by_contra nh
    have ha : i.1 ∈ s.block j := s.mem_block.mpr ⟨nh,by simp [hb,s.through]⟩
    rw [← e] at ha
    exact (s.mem_block.mp ha).1 rfl
  obtain ⟨r,t⟩ := i
  obtain ⟨r',t'⟩ := j
  change r = r' at same
  subst r'
  have ht := (s.once r x (s.mem_block.mp hx).1).unique hx (e ▸ hx : x ∈ s.block (r,t'))
  rw [ht]

end Scheme
end NRB
