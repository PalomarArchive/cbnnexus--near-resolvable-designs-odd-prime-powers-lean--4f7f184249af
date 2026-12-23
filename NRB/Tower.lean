module
public import NRB.Geometry
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Two successive quadratic extensions supply a four-dimensional space.
The imaginary part of the upper norm is an elliptic quadratic form. -/
@[expose] public section
noncomputable section
namespace NRB.Tower
open QuadraticAlgebra

abbrev Ext {A : Type} [Field A] (a : A) := QuadraticAlgebra A a 0

variable {F : Type} [Field F] {δ : F} [Fact (¬IsSquare δ)]
variable {D : Ext δ} [Fact (¬IsSquare D)]

instance finiteExt {A : Type} [Field A] [Fintype A] (a : A) : Fintype (Ext a) :=
  Fintype.ofEquiv (A × A) (equivProd a 0).symm

theorem card_ext {A : Type} [Field A] [Fintype A] (a : A) :
    Fintype.card (Ext a) = Fintype.card A ^ 2 := by
  rw [Fintype.card_congr (equivProd a 0), Fintype.card_prod, sq]

theorem ext_odd [Fintype F] (ho : Odd (Fintype.card F)) :
    ringChar (Ext δ) ≠ 2 := by
  rw [Ne,FiniteField.even_card_iff_char_two,card_ext]
  exact (Nat.odd_iff.mp (ho.pow (n := 2))).trans_ne (by decide)

omit [Fact (¬IsSquare δ)] in
theorem real {x : Ext δ} (h : x.im = 0) : x = .C x.re := by
  exact QuadraticAlgebra.ext rfl h

/-- Every scalar of the base field becomes a square in its quadratic extension. -/
theorem square [Fintype F] (ho : Odd (Fintype.card F)) {x : Ext δ} (h : x.im = 0) :
    IsSquare x := by
  by_cases hx : x = 0
  · rw [hx]; exact IsSquare.zero
  have hn : x.re ≠ 0 := by
    intro e
    exact hx ((real h).trans (by rw [e,C_zero]))
  rw [FiniteField.isSquare_iff (ext_odd ho) hx, card_ext]
  have exp : Fintype.card F ^ 2 / 2 =
      (Fintype.card F - 1) * ((Fintype.card F + 1) / 2) := by
    obtain ⟨n,hn'⟩ := ho
    rw [hn', Nat.add_sub_cancel, show 2 * n + 1 + 1 = (n + 1) * 2 by omega,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [show (2*n+1)^2 = (2*n)*(n+1)*2 + 1 by ring]
    omega
  rw [exp,pow_mul,real h,← C_pow,FiniteField.pow_card_sub_one_eq_one _ hn,C_one,one_pow]

theorem not_real [Fintype F] (ho : Odd (Fintype.card F)) : D.im ≠ 0 :=
  fun h => Fact.out (p := ¬ IsSquare D) (square ho h)

def innerK (x y : Ext D) := x.re * y.re - D * x.im * y.im

def form (D : Ext δ) : Ext D →ₗ[F] Ext D →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => (innerK x y).im)
    (by intros; simp [innerK]; ring)
    (by intros; simp [innerK]; ring)
    (by intros; simp [innerK]; ring)
    (by intros; simp [innerK]; ring)

section
omit [Fact (¬IsSquare D)]
theorem sym (x y : Ext D) : form D x y = form D y x := by
  change (innerK x y).im = (innerK y x).im
  congr 1
  unfold innerK
  ring

theorem diagK (x : Ext D) : innerK x x = norm x := by simp [innerK,norm_def]
theorem diag (x : Ext D) : form D x x = (norm x).im := congrArg QuadraticAlgebra.im (diagK x)
end

theorem real_ratio {a b : Ext δ} (ha : a.im = 0) (hb : b.im = 0) :
    (a / b).im = 0 := by
  rw [real ha,real hb,C_eq_algebraMap,← map_div₀,algebraMap_im]

/-- Orthogonal null vectors with the first nonzero are proportional over F.
The determinant squared times D is real, forcing that determinant to vanish. -/
theorem tangent [Fintype F] (ho : Odd (Fintype.card F)) {x y : Ext D}
    (hn : x ≠ 0) (hx : form D x x = 0) (hy : form D y y = 0) (h : form D x y = 0) :
    ∃ t : F, y = t • x := by
  rw [diag] at hx hy
  change (innerK x y).im = 0 at h
  let m := x.re * y.im - x.im * y.re
  have det : D * m ^ 2 = innerK x y ^ 2 - norm x * norm y := by
    simp only [m,innerK,norm_def]
    ring
  have rh : (D * m ^ 2).im = 0 := by
    rw [det]
    simp [sq,h,hx,hy]
  have mz : m = 0 := by
    by_contra ne
    have hs := (square ho rh).div (IsSquare.sq m)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 ne)] at hs
    exact Fact.out (p := ¬ IsSquare D) hs
  let k := innerK x y / norm x
  have nz : norm x ≠ 0 := mt norm_eq_zero_iff_eq_zero.mp hn
  have eq : y = k • x := by
    unfold k
    apply QuadraticAlgebra.ext
    · rw [re_smul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff nz]
      simp only [norm_def,innerK]
      unfold m at mz
      linear_combination D * x.im * mz
    · rw [im_smul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff nz]
      simp only [norm_def,innerK]
      unfold m at mz
      linear_combination x.re * mz
  refine ⟨k.re, eq.trans ?_⟩
  have ek := real (real_ratio h hx)
  change k = .C k.re at ek
  conv_lhs => rw [ek]
  apply QuadraticAlgebra.ext <;> simp only [re_smul, im_smul, smul_eq_mul, C_mul_eq_smul]

section Points
omit [Fact (¬IsSquare D)]

/-- A chart with the imaginary part of the first coordinate equal to 1,
and the point at infinity. -/
def point (D : Ext δ) : Option (Ext δ) → Ext D
  | none => 1
  | some y => ⟨⟨(D * y * y).im / 2, 1⟩, y⟩

theorem p_ne (x : Option (Ext δ)) : point D x ≠ 0 := by
  cases x with
  | none => exact one_ne_zero
  | some y =>
    intro e
    have : (1:F) = 0 := congrArg (fun v : Ext D => v.re.im) e
    exact one_ne_zero this

theorem p_null [NeZero (2:F)] (x : Option (Ext δ)) :
    form D (point D x) (point D x) = 0 := by
  rw [diag]
  cases x with
  | none => simp [point]
  | some y =>
    rw [point, norm_def]
    simp only [zero_mul, add_zero, im_sub, im_mul, mul_one]
    field_simp
    ring

theorem p_unique {x y : Option (Ext δ)} (k : F)
    (e : point D x = k • point D y) : x = y := by
  have ek : k ≠ 0 := by
    intro hk
    rw [hk,zero_smul] at e
    exact p_ne x e
  have a := congrArg (fun v : Ext D => v.re.im) e
  cases x <;> cases y <;> simp [point] at a ⊢
  · exact ek a.symm
  subst k
  rw [one_smul] at e
  exact congrArg QuadraticAlgebra.im e

end Points

variable [Fintype F] [NeZero (2:F)] (ho : Odd (Fintype.card F))

include ho in
theorem p_apart (x y : Option (Ext δ)) (hne : x ≠ y) :
    form D (point D x) (point D y) ≠ 0 := by
  intro hz
  obtain ⟨a,ha⟩ := tangent ho (p_ne x) (p_null x) (p_null y) hz
  exact hne (p_unique a ha).symm

include ho in
theorem p_anis (x y : Option (Ext δ)) (hne : x ≠ y) (v : Ext D)
    (hx : form D (point D x) v = 0) (hy : form D (point D y) v = 0)
    (hv : form D v v = 0) : v = 0 := by
  obtain ⟨a,rfl⟩ := tangent ho (p_ne x) (p_null x) hv hx
  rw [map_smul,smul_eq_mul] at hy
  rw [(mul_eq_zero.mp hy).resolve_right (p_apart ho y x hne.symm),zero_smul]

include ho in
theorem roots (D : Ext δ) : ∃ r : Option (Ext δ) → Ext δ,
    ∀ x, (r x) ^ 2 = norm (point D x) := by
  have he (x : Option (Ext δ)) : ∃ a : Ext δ, a ^ 2 = norm (point D x) := by
    have hn := p_null (D := D) x
    rw [diag] at hn
    obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp (square ho hn)
    exact ⟨a,ha.symm⟩
  exact Classical.axiomOfChoice he

end NRB.Tower
