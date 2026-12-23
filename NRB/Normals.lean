module
public import NRB.Tower

/-!
Write x for a player vector and choose r with r² = N(x).
Use z = (w + tr)(x/r), where w is the upper quadratic generator.
The norm of z determines tr up to sign. A single bit distinguishes
the two signs, or the two types of r when t is zero.
-/
@[expose] public section
noncomputable section
namespace NRB.Tower
open QuadraticAlgebra
open scoped Classical

variable {F : Type} [Field F] {δ : F} [Fact (¬IsSquare δ)]
variable {D : Ext δ} [Fact (¬IsSquare D)]
variable {r : Option (Ext δ) → Ext δ} (hr : ∀ x, (r x) ^ 2 = norm (point D x))

include hr in
theorem rn (x : Option (Ext δ)) : r x ≠ 0 := by
  intro he
  exact p_ne x (norm_eq_zero_iff_eq_zero.mp (by rw [← hr,he]; simp))

def label (r : Option (Ext δ) → Ext δ) (i : Option (Ext δ) × F) : Ext δ := i.2 • r i.1

def factor (D : Ext δ) (a : Ext δ) : Ext D := ⟨a,1⟩

def normal (D : Ext δ) (r : Option (Ext δ) → Ext δ) (i : Option (Ext δ) × F) : Ext D :=
  factor D (label r i) * ((r i.1)⁻¹ • point D i.1)

omit [Fact (¬IsSquare D)] in
theorem down (t : F) (x : Ext D) :
    (QuadraticAlgebra.C t : Ext δ) • x = t • x := by
  apply QuadraticAlgebra.ext <;> simp only [re_smul,im_smul,smul_eq_mul,C_mul_eq_smul]

include hr in
theorem pen (x : Option (Ext δ)) (t : F) :
    normal D r (x,t) = normal D r (x,0) + t • point D x := by
  have eq : factor D (label r (x,t)) = factor D (label r (x,0)) + .C (t • r x) := by
    apply QuadraticAlgebra.ext <;> simp [factor,label]
  unfold normal
  rw [eq, add_mul, C_mul_eq_smul]
  dsimp only
  rw [smul_smul,smul_mul_assoc,mul_inv_cancel₀ (rn hr x),smul_one_smul]

include hr in
theorem norm_z (i : Option (Ext δ) × F) :
    norm (normal D r i) = (label r i) ^ 2 - D := by
  have hn : norm ((r i.1)⁻¹ • point D i.1) = 1 := by
    rw [norm_smul,smul_eq_mul,← hr,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 (rn hr _))]
  rw [normal,map_mul,hn,mul_one]
  simp [factor,norm_def,sq]

variable [NeZero (2:F)]

include hr in
theorem level (i : Option (Ext δ) × F) :
    form D (normal D r i) (normal D r i) = -D.im := by
  have hx := p_null (D := D) i.1
  rw [diag] at hx
  rw [diag,norm_z hr,label,← C_mul_eq_smul,mul_pow,hr,← C_pow,C_mul_eq_smul]
  simp [hx]

include hr in
theorem through (i : Option (Ext δ) × F) :
    form D (point D i.1) (normal D r i) = 0 := by
  obtain ⟨x,t⟩ := i
  rw [pen hr, map_add, map_smul]
  simp only [p_null, smul_zero,add_zero]
  change (innerK _ _).im = 0
  have eq : innerK (point D x) (normal D r (x,0)) = 0 := by
    simp only [innerK,normal,factor,label,zero_smul,re_mul,im_mul,re_smul,im_smul,smul_eq_mul]
    ring
  rw [eq,im_zero]

variable [Fintype F]

def idx (a : Ext δ) := Fintype.equivFin (Ext δ) a

def bit (r : Option (Ext δ) → Ext δ) (i : Option (Ext δ) × F) : Bool :=
  if label r i = 0 then decide ((r i.1).im = 0)
  else decide (idx (label r i) < idx (-label r i))

omit [NeZero (2:F)] [Fact (¬IsSquare D)] in
lemma bit_eq {i j : Option (Ext δ) × F} (hb : bit r i = bit r j)
    (hl : label r i ^ 2 = label r j ^ 2) : label r i = label r j := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hl with e|e
  · exact e
  by_contra ne
  have h : label r j ≠ 0 := by intro h; simp [h] at e ne; exact ne e
  have hn := (Fintype.equivFin (Ext δ)).injective.ne ne
  change idx (label r i) ≠ idx (label r j) at hn
  rw [e] at hn
  simp [bit,e,h] at hb
  exact (lt_or_gt_of_ne hn).elim (fun h => (asymm h (hb.mp h))) (fun h => (asymm h (hb.mpr h)))

omit [Fact (¬IsSquare δ)] [Fact (¬IsSquare D)] [Fintype F] in
lemma real_or_imag {a : Ext δ} (h : (a ^ 2).im = 0) : a.re = 0 ∨ a.im = 0 := by
  rw [sq,im_mul,zero_mul,zero_mul,add_zero,mul_comm a.im,← two_mul] at h
  exact mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (NeZero.ne _))

include hr in
lemma ratio {i j : Option (Ext δ) × F} (hb : bit r i = bit r j)
    (hl : label r i = label r j) : (r i.1 / r j.1).im = 0 := by
  have rn' := rn hr
  by_cases h : label r j = 0
  · simp [bit,hl,h] at hb
    have either (x : Option (Ext δ)) : (r x).re = 0 ∨ (r x).im = 0 := by
      apply real_or_imag
      rw [hr,← diag,p_null]
    by_cases hz : (r i.1).im = 0
    · exact real_ratio hz (hb.mp hz)
    have ha := (either i.1).resolve_right hz
    have hc := (either j.1).resolve_right (mt hb.mpr hz)
    rw [← mul_div_mul_right (r i.1) (r j.1) (rn' j.1)]
    apply real_ratio <;> simp [ha,hc]
  · have nz : i.2 ≠ 0 := by
      intro ht
      apply h
      rw [← hl,label,ht,zero_smul]
    unfold label at hl
    rw [← C_mul_eq_smul,← C_mul_eq_smul] at hl
    have non : (QuadraticAlgebra.C i.2 : Ext δ) ≠ 0 := mt C_eq_zero_iff.mp nz
    rw [show r i.1 / r j.1 = (QuadraticAlgebra.C j.2 : Ext δ) / .C i.2 from
      (div_eq_div_iff (rn' _) non).mpr (by rw [mul_comm]; exact hl)]
    exact real_ratio rfl rfl

include hr in
theorem sep (i j : Option (Ext δ) × F) (hb : bit r i = bit r j)
    (e : normal D r i = normal D r j ∨ normal D r i = -normal D r j) : i = j := by
  have en : norm (normal D r i) = norm (normal D r j) := by
    rcases e with h|h
    · rw [h]
    · rw [h,norm_neg]
  rw [norm_z hr,norm_z hr] at en
  have el := bit_eq hb (sub_left_inj.mp en)
  have nz : factor D (label r j) ≠ 0 := fun h =>
    one_ne_zero (α := Ext δ) (congrArg QuadraticAlgebra.im h)
  have er := real (ratio hr hb el)
  have id : i.1 = j.1 := by
    unfold normal at e
    rw [el,← mul_neg] at e
    have scale (x : Option (Ext δ)) :
        r x • ((r x)⁻¹ • point D x) = point D x := by
      rw [smul_smul,mul_inv_cancel₀ (rn hr _),one_smul]
    rcases e with e|e
    · have eh := congrArg (fun v : Ext D => r i.1 • v) (mul_left_cancel₀ nz e)
      rw [scale,smul_smul,← div_eq_mul_inv,er,down] at eh
      exact p_unique _ eh
    · have eh := congrArg (fun v : Ext D => r i.1 • v) (mul_left_cancel₀ nz e)
      rw [scale,smul_neg,smul_smul,← div_eq_mul_inv,er,down,← neg_smul] at eh
      exact p_unique _ eh
  apply Prod.ext id
  unfold label at el
  rw [id,← C_mul_eq_smul,← C_mul_eq_smul] at el
  exact C_inj.mp (mul_right_cancel₀ (rn hr _) el)

def scheme (ho : Odd (Fintype.card F)) (hr : ∀ x, (r x) ^ 2 = norm (point D x)) :
    Scheme F (Ext D) (Option (Ext δ)) where
  dim := by rw [card_ext,card_ext,← pow_mul]
  players := by rw [Fintype.card_option,card_ext]
  B := form D
  symm := sym
  p := point D
  null := p_null
  apart := p_apart ho
  anis := p_anis ho
  c := -D.im
  nz := neg_ne_zero.mpr (not_real ho)
  z := normal D r
  level := level hr
  through := through hr
  pencil := pen hr
  tag := bit r
  separate := sep hr

end NRB.Tower
