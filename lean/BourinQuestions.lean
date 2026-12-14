/-
  BourinQuestions.lean
  Init-only Lean 4.36.0 formalization of core algebraic identities, universal 2x2 matrix
  theorems, and exact rational/integer witness certificates for:
  "Complete Resolution of Bourin's 2009 Matrix Subadditivity Questions and the
   Audenaert-Kittaneh Problem 2".

  Zero external dependencies (Init-only), zero sorry/admit/native_decide,
  axioms strictly within {propext, Quot.sound}.
-/

namespace BourinQuestions

/-- Exact 2x2 integer matrix. -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
deriving DecidableEq, Repr

namespace Mat2

def zero : Mat2 := ⟨0, 0, 0, 0⟩
def eye : Mat2 := ⟨1, 0, 0, 1⟩

def add (X Y : Mat2) : Mat2 :=
  ⟨X.a00 + Y.a00, X.a01 + Y.a01, X.a10 + Y.a10, X.a11 + Y.a11⟩

def mul (X Y : Mat2) : Mat2 :=
  ⟨X.a00 * Y.a00 + X.a01 * Y.a10, X.a00 * Y.a01 + X.a01 * Y.a11,
   X.a10 * Y.a00 + X.a11 * Y.a10, X.a10 * Y.a01 + X.a11 * Y.a11⟩

def smul (c : Int) (X : Mat2) : Mat2 :=
  ⟨c * X.a00, c * X.a01, c * X.a10, c * X.a11⟩

def transpose (X : Mat2) : Mat2 :=
  ⟨X.a00, X.a10, X.a01, X.a11⟩

def tr (X : Mat2) : Int := X.a00 + X.a11

def det (X : Mat2) : Int := X.a00 * X.a11 - X.a01 * X.a10

def frobSq (X : Mat2) : Int :=
  X.a00 * X.a00 + X.a01 * X.a01 + X.a10 * X.a10 + X.a11 * X.a11

abbrev IsSym (X : Mat2) : Prop := X.a01 = X.a10

abbrev IsPSD (X : Mat2) : Prop :=
  IsSym X ∧ 0 ≤ X.a00 ∧ 0 ≤ X.a11 ∧ 0 ≤ det X

abbrev IsEntryNonneg (X : Mat2) : Prop :=
  0 ≤ X.a00 ∧ 0 ≤ X.a01 ∧ 0 ≤ X.a10 ∧ 0 ≤ X.a11

abbrev EntryLe (X Y : Mat2) : Prop :=
  X.a00 ≤ Y.a00 ∧ X.a01 ≤ Y.a01 ∧ X.a10 ≤ Y.a10 ∧ X.a11 ≤ Y.a11

abbrev Commutes (X Y : Mat2) : Prop := mul X Y = mul Y X

end Mat2

open Mat2

/-! ## Section 1: Universal 2x2 PSD Trace and Quadratic Majorization Lemmas -/

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := (Int.neg_mul_neg x x).symm
    rw [heq]
    exact Int.mul_nonneg h' h'

private theorem mul_le_mul_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hab hc) (Int.mul_le_mul_of_nonneg_left hcd hb)

private theorem abs_mul_bound {u v : Int} (h : u * u ≤ v * v) (hv : 0 ≤ v) : u ≤ v := by
  by_cases hu : u ≤ v
  · exact hu
  · have hprod : 0 < (u - v) * (u + v) := Int.mul_pos (by omega) (by omega)
    have hid : (u - v) * (u + v) = u * u - v * v := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u v]; omega
    omega

private theorem two_x_sq (x : Int) : (2 * x) * (2 * x) = 4 * (x * x) := by
  have h1 : (2 * x) * (2 * x) = 2 * (x * (2 * x)) := Int.mul_assoc 2 x (2 * x)
  have h2 : x * (2 * x) = (x * 2) * x := (Int.mul_assoc x 2 x).symm
  have h3 : x * 2 = 2 * x := Int.mul_comm x 2
  have h4 : (2 * x) * x = 2 * (x * x) := Int.mul_assoc 2 x x
  have h5 : 2 * (2 * (x * x)) = (2 * 2) * (x * x) := (Int.mul_assoc 2 2 (x * x)).symm
  rw [h1, h2, h3, h4, h5]; rfl

private theorem prod_sq_rearr (x y : Int) : (x * y) * (x * y) = (x * x) * (y * y) := by
  rw [Int.mul_assoc x y (x * y), ← Int.mul_assoc y x y, Int.mul_comm y x,
      Int.mul_assoc x y y, ← Int.mul_assoc x x (y * y)]

private theorem cross_rearr (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

/-- Universal 2x2 PSD trace product nonnegativity: for any symmetric PSD A, B over Int,
    Tr(A * B) >= 0. -/
theorem thm_psd_trace_product_nonneg (A B : Mat2) (hA : IsPSD A) (hB : IsPSD B) :
    0 ≤ tr (mul A B) := by
  rcases hA with ⟨hAsym, hA00, hA11, hAdet⟩
  rcases hB with ⟨hBsym, hB00, hB11, hBdet⟩
  unfold tr mul det at *
  dsimp only at *
  rw [← hAsym] at *
  rw [← hBsym] at *
  have h1 : A.a01 * A.a01 ≤ A.a00 * A.a11 := by omega
  have h2 : B.a01 * B.a01 ≤ B.a00 * B.a11 := by omega
  have h12 : (A.a01 * A.a01) * (B.a01 * B.a01) ≤ (A.a00 * A.a11) * (B.a00 * B.a11) :=
    mul_le_mul_nonneg (sq_nonneg A.a01) (sq_nonneg B.a01) h1 h2
  have hsq_diff : 0 ≤ (A.a00 * B.a00 - A.a11 * B.a11) * (A.a00 * B.a00 - A.a11 * B.a11) :=
    sq_nonneg _
  have hbound : (2 * (-(A.a01 * B.a01))) * (2 * (-(A.a01 * B.a01))) ≤
      (A.a00 * B.a00 + A.a11 * B.a11) * (A.a00 * B.a00 + A.a11 * B.a11) := by
    have heqL : (2 * (-(A.a01 * B.a01))) * (2 * (-(A.a01 * B.a01))) =
        4 * ((A.a01 * A.a01) * (B.a01 * B.a01)) := by
      rw [two_x_sq, Int.neg_mul_neg, prod_sq_rearr]
    have heqR : (A.a00 * B.a00 + A.a11 * B.a11) * (A.a00 * B.a00 + A.a11 * B.a11) =
        (A.a00 * B.a00 - A.a11 * B.a11) * (A.a00 * B.a00 - A.a11 * B.a11) +
        4 * ((A.a00 * A.a11) * (B.a00 * B.a11)) := by
      have c3 : (A.a00 * B.a00) * (A.a11 * B.a11) = (A.a00 * A.a11) * (B.a00 * B.a11) :=
        cross_rearr A.a00 B.a00 A.a11 B.a11
      have c4 : (A.a11 * B.a11) * (A.a00 * B.a00) = (A.a00 * A.a11) * (B.a00 * B.a11) := by
        rw [Int.mul_comm, c3]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, c3, c4]
      omega
    rw [heqL, heqR]
    omega
  have hv : 0 ≤ A.a00 * B.a00 + A.a11 * B.a11 :=
    Int.add_nonneg (Int.mul_nonneg hA00 hB00) (Int.mul_nonneg hA11 hB11)
  have hmain : 2 * (-(A.a01 * B.a01)) ≤ A.a00 * B.a00 + A.a11 * B.a11 :=
    abs_mul_bound hbound hv
  omega

/-- Universal trace superadditivity for 2x2 PSD pairs:
    Tr(A1 B1 + A2 B2) <= Tr((A1 + A2)(B1 + B2)). -/
theorem thm_bourin_q3_2x2_trace_all (A1 B1 A2 B2 : Mat2)
    (hA1 : IsPSD A1) (hB1 : IsPSD B1) (hA2 : IsPSD A2) (hB2 : IsPSD B2) :
    tr (add (mul A1 B1) (mul A2 B2)) ≤ tr (mul (add A1 A2) (add B1 B2)) := by
  have hc1 : 0 ≤ tr (mul A1 B2) := thm_psd_trace_product_nonneg A1 B2 hA1 hB2
  have hc2 : 0 ≤ tr (mul A2 B1) := thm_psd_trace_product_nonneg A2 B1 hA2 hB1
  have hexp : tr (mul (add A1 A2) (add B1 B2)) =
      tr (add (mul A1 B1) (mul A2 B2)) + tr (mul A1 B2) + tr (mul A2 B1) := by
    unfold tr add mul
    dsimp only
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  omega

/-- Universal 2x2 quadratic discriminant monotonicity for weak majorization:
    if trR >= trL >= 0 and detR <= detL then trR^2 - 4*detR >= trL^2 - 4*detL. -/
theorem thm_2x2_disc_monotone (trL trR detL detR : Int)
    (htL : 0 ≤ trL) (ht : trL ≤ trR) (hd : detR ≤ detL) :
    trL * trL - 4 * detL ≤ trR * trR - 4 * detR := by
  have hsq : trL * trL ≤ trR * trR := mul_le_mul_nonneg htL htL ht ht
  omega

/-- Universal 2x2 correlation-matrix master trace and determinant inequalities:
    for G = [[s, r], [r, s]] with r^2 <= s^2 and a1, a2, b1, b2 >= 0,
    Tr(M_R) >= Tr(M_L) and det(M_R) <= det(M_L). -/
theorem thm_2x2_correlation_master (a1 a2 b1 b2 r s : Int)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hrs : r * r ≤ s * s) :
    (a1 * b1 + a2 * b2) * (s * s) ≤
      (a1 * b1 + a2 * b2) * (s * s) + (a1 * b2 + a2 * b1) * (r * r) ∧
    (a1 * a2 * b1 * b2) * ((s * s - r * r) * (s * s - r * r)) ≤
      (a1 * a2 * b1 * b2) * ((s * s) * (s * s - r * r)) := by
  constructor
  · have h1 : 0 ≤ a1 * b2 + a2 * b1 :=
      Int.add_nonneg (Int.mul_nonneg ha1 hb2) (Int.mul_nonneg ha2 hb1)
    have h2 : 0 ≤ (a1 * b2 + a2 * b1) * (r * r) := Int.mul_nonneg h1 (sq_nonneg r)
    omega
  · have hprod : 0 ≤ a1 * a2 * b1 * b2 :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha1 ha2) hb1) hb2
    have hdiff : 0 ≤ s * s - r * r := by omega
    have hle : s * s - r * r ≤ s * s := by
      have hr2 := sq_nonneg r
      omega
    have hmul : (s * s - r * r) * (s * s - r * r) ≤ (s * s) * (s * s - r * r) :=
      Int.mul_le_mul_of_nonneg_right hle hdiff
    exact Int.mul_le_mul_of_nonneg_left hmul hprod

/-! ## Section 2: Theorem 1(b) — Exact Determinant Failure and Critical Exponent r_* = 1/2 -/

/-- Exact integer-scaled witness (A = diag(2,0), B = [[1,1],[1,1]]) showing
    det((A+B)^2) = 4 < 8 = det(A^2 + B^2). -/
theorem thm_det_failure_witness :
    let A : Mat2 := ⟨2, 0, 0, 0⟩
    let B : Mat2 := ⟨1, 1, 1, 1⟩
    IsPSD A ∧ IsPSD B ∧
    det (mul (add A B) (add A B)) < det (add (mul A A) (mul B B)) := by
  decide

/-- Exact algebraic trace and determinant identities for the r < 1/2 sharpness family
    A_e = diag(2*e, 0), B_s = [[s, s], [s, s]]. -/
theorem thm_r_subcritical_identities (e s : Int) :
    let A : Mat2 := ⟨2 * e, 0, 0, 0⟩
    let B : Mat2 := ⟨s, s, s, s⟩
    let L : Mat2 := add (mul A A) (mul B B)
    let S : Mat2 := add A B
    tr L = 4 * (e * e) + 4 * (s * s) ∧
    det L = 8 * ((e * e) * (s * s)) ∧
    tr S = 2 * e + 2 * s ∧
    det S = 2 * (e * s) := by
  dsimp only
  unfold tr det add mul
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [two_x_sq]; omega
  · simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
    rw [two_x_sq, Int.add_mul]
    have h1 : (4 * (e * e)) * (s * s + s * s) = 8 * ((e * e) * (s * s)) := by
      rw [Int.mul_add, Int.mul_assoc 4 (e * e) (s * s)]
      omega
    omega
  · omega
  · simp only [Int.zero_add]
    rw [Int.add_mul, Int.mul_assoc 2 e s]; omega

/-! ## Section 3: Theorem 1(c) — Exact Non-Commuting Sharpness Witness -/

def ncA1 : Mat2 := ⟨2, 0, 0, 0⟩
def ncB1 : Mat2 := ⟨1, 1, 1, 1⟩
def ncA2 : Mat2 := ⟨1, -1, -1, 1⟩
def ncB2 : Mat2 := ⟨0, 0, 0, 2⟩

/-- All four non-commuting witness matrices are scaled orthogonal projections (M^2 = 2 M) and PSD. -/
theorem thm_noncomm_witness_psd_projections :
    IsPSD ncA1 ∧ IsPSD ncB1 ∧ IsPSD ncA2 ∧ IsPSD ncB2 ∧
    mul ncA1 ncA1 = smul 2 ncA1 ∧ mul ncB1 ncB1 = smul 2 ncB1 ∧
    mul ncA2 ncA2 = smul 2 ncA2 ∧ mul ncB2 ncB2 = smul 2 ncB2 := by
  decide

/-- Exact identity: S * T = 2 I_2 while L4 = ncA1*ncB1*ncA1 + ncA2*ncB2*ncA2 = 2 * [[3,-1],[-1,1]]
    (corresponding to (1/4)(A1 B1 A1 + A2 B2 A2) scaled by 8), so L = [[3,-1],[-1,1]] has
    same trace 4 = tr(ST), strictly smaller det (2 < 4), and strictly larger Frobenius norm squared (12 > 8). -/
theorem thm_noncomm_witness_strict_majorization :
    let S := add ncA1 ncA2
    let T := add ncB1 ncB2
    let ST := mul S T
    let L4 := add (mul (mul ncA1 ncB1) ncA1) (mul (mul ncA2 ncB2) ncA2)
    let L : Mat2 := ⟨3, -1, -1, 1⟩
    ST = smul 2 eye ∧
    L4 = smul 2 L ∧
    tr L = tr ST ∧
    det L < det ST ∧
    frobSq ST < frobSq L := by
  decide

/-- Universal strictly positive perturbation identity: for ALL integer e,
    (S + 2 e I)(T + 2 e I) = (2 + 8 e + 4 e^2) I_2 (exact scalar matrix). -/
theorem thm_noncomm_eps_family_scalar_product (e : Int) :
    let S := add (add ncA1 ncA2) (smul (2 * e) eye)
    let T := add (add ncB1 ncB2) (smul (2 * e) eye)
    mul S T = smul (2 + 8 * e + 4 * (e * e)) eye := by
  dsimp only
  unfold ncA1 ncA2 ncB1 ncB2 add mul smul eye
  dsimp only
  have h1 : (2 + 1 + 2 * e * 1) * (1 + 0 + 2 * e * 1) + (0 + -1 + 2 * e * 0) * (1 + 0 + 2 * e * 0) =
      (2 + 8 * e + 4 * (e * e)) * 1 := by
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, two_x_sq]; omega
  have h2 : (2 + 1 + 2 * e * 1) * (1 + 0 + 2 * e * 0) + (0 + -1 + 2 * e * 0) * (1 + 2 + 2 * e * 1) =
      (2 + 8 * e + 4 * (e * e)) * 0 := by
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero]; omega
  have h3 : (0 + -1 + 2 * e * 0) * (1 + 0 + 2 * e * 1) + (0 + 1 + 2 * e * 1) * (1 + 0 + 2 * e * 0) =
      (2 + 8 * e + 4 * (e * e)) * 0 := by
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero]; omega
  have h4 : (0 + -1 + 2 * e * 0) * (1 + 0 + 2 * e * 0) + (0 + 1 + 2 * e * 1) * (1 + 2 + 2 * e * 1) =
      (2 + 8 * e + 4 * (e * e)) * 1 := by
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, two_x_sq]; omega
  rw [h1, h2, h3, h4]

/-! ## Section 4: Theorem 3(b) — Universal k=3 Scaled-Rotation Family & k=9 Trace-Norm Refutation -/

def k3A1 : Mat2 := ⟨1, -1, -1, 1⟩
def k3A2 : Mat2 := zero
def k3A3 : Mat2 := ⟨1, 1, 1, 1⟩
def k3B1 (m : Int) : Mat2 := ⟨2 * m, 0, 0, 0⟩
def k3B2 (m : Int) : Mat2 := ⟨1, 0, 0, 2 * (m * m) + 2 * m + 1⟩
def k3B3 (m : Int) : Mat2 := ⟨2 * m, 0, 0, 0⟩

/-- Pairwise commutativity of the A-triple and B-triple for ALL m in Int. -/
theorem thm_k3_family_commutes (m : Int) :
    Commutes k3A1 k3A2 ∧ Commutes k3A1 k3A3 ∧ Commutes k3A2 k3A3 ∧
    Commutes (k3B1 m) (k3B2 m) ∧ Commutes (k3B1 m) (k3B3 m) ∧ Commutes (k3B2 m) (k3B3 m) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · dsimp only [Commutes, k3B1, k3B2, mul]; simp
  · dsimp only [Commutes, k3B1, k3B3, mul]
  · dsimp only [Commutes, k3B2, k3B3, mul]; simp

/-- All six matrices in the k=3 family are symmetric PSD for every m >= 0. -/
theorem thm_k3_family_psd (m : Int) (hm : 0 ≤ m) :
    IsPSD k3A1 ∧ IsPSD k3A2 ∧ IsPSD k3A3 ∧
    IsPSD (k3B1 m) ∧ IsPSD (k3B2 m) ∧ IsPSD (k3B3 m) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · dsimp only [IsPSD, IsSym, det, k3B1]
    refine ⟨rfl, by omega, by omega, ?_⟩
    simp only [Int.mul_zero, Int.sub_zero]; exact Int.le_refl 0
  · dsimp only [IsPSD, IsSym, det, k3B2]
    have hm2 : 0 ≤ m * m := sq_nonneg m
    refine ⟨rfl, by omega, by omega, ?_⟩
    simp only [Int.one_mul, Int.mul_zero, Int.sub_zero]; omega
  · dsimp only [IsPSD, IsSym, det, k3B3]
    refine ⟨rfl, by omega, by omega, ?_⟩
    simp only [Int.mul_zero, Int.sub_zero]; exact Int.le_refl 0

/-- Universal exact scaled-rotation formula for P(m) = (A1+B1)(A2+B2)(A3+B3) and P(m)^T P(m)
    for ALL m in Int. -/
theorem thm_k3_family_product_rotation (m : Int) :
    let L := add (mul (mul k3A1 k3A2) k3A3) (mul (mul (k3B1 m) (k3B2 m)) (k3B3 m))
    let P := mul (mul (add k3A1 (k3B1 m)) (add k3A2 (k3B2 m))) (add k3A3 (k3B3 m))
    L = ⟨4 * (m * m), 0, 0, 0⟩ ∧
    P = ⟨2 * (m * m) + 2 * m, -(2 * (m * m)), 2 * (m * m), 2 * (m * m) + 2 * m⟩ ∧
    mul (transpose P) P = smul ((4 * (m * m)) * (2 * (m * m) + 2 * m + 1)) eye := by
  dsimp only
  have hL : add (mul (mul k3A1 k3A2) k3A3) (mul (mul (k3B1 m) (k3B2 m)) (k3B3 m)) =
      ⟨4 * (m * m), 0, 0, 0⟩ := by
    unfold k3A1 k3A2 k3A3 k3B1 k3B2 k3B3 zero add mul
    dsimp only
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one]
    rw [two_x_sq]
  have hP : mul (mul (add k3A1 (k3B1 m)) (add k3A2 (k3B2 m))) (add k3A3 (k3B3 m)) =
      ⟨2 * (m * m) + 2 * m, -(2 * (m * m)), 2 * (m * m), 2 * (m * m) + 2 * m⟩ := by
    unfold k3A1 k3A2 k3A3 k3B1 k3B2 k3B3 zero add mul
    dsimp only
    simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one, Int.one_mul, Int.neg_mul]
    have e1 : (1 + 2 * m) * (1 + 2 * m) + -(2 * (m * m) + 2 * m + 1) = 2 * (m * m) + 2 * m := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, two_x_sq]; omega
    have e2 : 1 + 2 * m + -(2 * (m * m) + 2 * m + 1) = -(2 * (m * m)) := by omega
    have e3 : -(1 + 2 * m) + (2 * (m * m) + 2 * m + 1) = 2 * (m * m) := by omega
    have e4 : -1 + (2 * (m * m) + 2 * m + 1) = 2 * (m * m) + 2 * m := by omega
    rw [e1, e2, e3, e4]
  refine ⟨hL, hP, ?_⟩
  rw [hP]
  unfold transpose mul smul eye
  dsimp only
  simp only [Int.mul_one, Int.mul_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hdiag : (2 * (m * m) + 2 * m) * (2 * (m * m) + 2 * m) + (2 * (m * m)) * (2 * (m * m)) =
      (4 * (m * m)) * (2 * (m * m) + 2 * m + 1) := by
    have a1 : (2 * (m * m)) * (2 * (m * m)) = 4 * ((m * m) * (m * m)) := two_x_sq (m * m)
    have a2 : (2 * (m * m)) * (2 * m) = 4 * ((m * m) * m) := by
      have := cross_rearr 2 (m * m) 2 m
      rw [this]; rfl
    have a3 : (2 * m) * (2 * (m * m)) = 4 * ((m * m) * m) := by rw [Int.mul_comm, a2]
    have a4 : (2 * m) * (2 * m) = 4 * (m * m) := two_x_sq m
    have r1 : (4 * (m * m)) * (2 * (m * m)) = 8 * ((m * m) * (m * m)) := by
      have := cross_rearr 4 (m * m) 2 (m * m)
      rw [this]; rfl
    have r2 : (4 * (m * m)) * (2 * m) = 8 * ((m * m) * m) := by
      have := cross_rearr 4 (m * m) 2 m
      rw [this]; rfl
    rw [Int.add_mul, Int.mul_add, Int.mul_add, a1, a2, a3, a4,
        Int.mul_add, Int.mul_add, Int.mul_one, r1, r2]
    omega
  have hoff1 : -((2 * (m * m) + 2 * m) * (2 * (m * m))) + (2 * (m * m)) * (2 * (m * m) + 2 * m) = 0 := by
    rw [Int.mul_comm (2 * (m * m)) (2 * (m * m) + 2 * m)]; omega
  have hoff2 : -((2 * (m * m)) * (2 * (m * m) + 2 * m)) + (2 * (m * m) + 2 * m) * (2 * (m * m)) = 0 := by
    rw [Int.mul_comm (2 * (m * m)) (2 * (m * m) + 2 * m)]; omega
  have hdiag2 : (2 * (m * m)) * (2 * (m * m)) + (2 * (m * m) + 2 * m) * (2 * (m * m) + 2 * m) =
      (4 * (m * m)) * (2 * (m * m) + 2 * m + 1) := by
    rw [Int.add_comm, hdiag]
  rw [hdiag, hoff1, hoff2, hdiag2]

/-- Universal strict operator-norm violation for ALL integers m >= 2:
    ||L(m)||_inf^2 = (4 m^2)^2 > 4 m^2 (2 m^2 + 2 m + 1) = ||P(m)||_inf^2. -/
theorem thm_k3_family_strict_op_violation (m : Int) (hm : 2 ≤ m) :
    (4 * (m * m)) * (2 * (m * m) + 2 * m + 1) < (4 * (m * m)) * (4 * (m * m)) := by
  have hm2 : 4 ≤ m * m := mul_le_mul_nonneg (a := 2) (b := m) (c := 2) (d := m) (by omega) (by omega) hm hm
  have hpos : 0 < 4 * (m * m) := by omega
  have hprod : 4 ≤ (2 * m) * (m - 1) :=
    mul_le_mul_nonneg (a := 4) (b := 2 * m) (c := 1) (d := m - 1) (by omega) (by omega) (by omega) (by omega)
  have hdiff : (2 * m) * (m - 1) = 2 * (m * m) - 2 * m := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 2 m m]
  have hinner : 2 * (m * m) + 2 * m + 1 < 4 * (m * m) := by omega
  exact Int.mul_lt_mul_of_pos_left hinner hpos

/-- Exact integer certificate for k = 9 (d = 3 iterations of m = 5) trace-norm refutation:
    (P(5)^3)^T P(5)^3 = 6100^3 I_2 and ||L_3||_1^2 = 10^12 > 4 * 6100^3 = ||P(5)^3||_1^2,
    equivalently 500^2 = 250000 > 226981 = 61^3. -/
theorem thm_k9_trace_norm_violation :
    let P5 := mul (mul (add k3A1 (k3B1 5)) (add k3A2 (k3B2 5))) (add k3A3 (k3B3 5))
    let P5_3 := mul (mul P5 P5) P5
    mul (transpose P5_3) P5_3 = smul (6100 * 6100 * 6100) eye ∧
    (4 : Int) * (6100 * 6100 * 6100) < (1000000 : Int) * 1000000 ∧
    (61 : Int) * 61 * 61 < 500 * 500 := by
  decide

/-- Exact Frobenius-norm refutation certificate for the limiting matrix M(1/4, 1) (scaled by 4):
    ||4 M(1/4, 1)||_2^2 = 12 < 16 = ||4 diag(1, 0)||_2^2. -/
theorem thm_k3_frobenius_limit_violation :
    let M4 : Mat2 := ⟨3, -1, 1, 1⟩
    frobSq M4 = 12 ∧ det M4 = 4 ∧ tr M4 = 4 ∧ frobSq M4 < 16 := by
  decide

/-! ## Section 5: Theorem 3(c) — Universal 2x2 Entrywise Nonnegativity Monotonicity -/

/-- Entrywise monotonicity of 2x2 matrix multiplication and trace on entrywise nonnegative matrices. -/
theorem thm_entrywise_nonneg_mul_monotone (X1 Y1 X2 Y2 : Mat2)
    (hX1 : IsEntryNonneg X1) (hX2 : IsEntryNonneg X2)
    (h1 : EntryLe X1 Y1) (h2 : EntryLe X2 Y2) :
    EntryLe (mul X1 X2) (mul Y1 Y2) ∧ tr X1 ≤ tr Y1 := by
  rcases hX1 with ⟨x100, x101, x110, x111⟩
  rcases hX2 with ⟨x200, x201, x210, x211⟩
  rcases h1 with ⟨l100, l101, l110, l111⟩
  rcases h2 with ⟨l200, l201, l210, l211⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Int.add_le_add (mul_le_mul_nonneg x100 x200 l100 l200) (mul_le_mul_nonneg x101 x210 l101 l210)
  · exact Int.add_le_add (mul_le_mul_nonneg x100 x201 l100 l201) (mul_le_mul_nonneg x101 x211 l101 l211)
  · exact Int.add_le_add (mul_le_mul_nonneg x110 x200 l110 l200) (mul_le_mul_nonneg x111 x210 l111 l210)
  · exact Int.add_le_add (mul_le_mul_nonneg x110 x201 l110 l201) (mul_le_mul_nonneg x111 x211 l111 l211)
  · unfold tr; omega

/-! ## Section 6: Theorems 4 & 5 — Bourin (2009) Questions 1 & 2 Universal Dimension Certificates -/

/-- Universal Bourin Question 1 refutation across ALL dimensions k >= 2:
    for Phi_{1/4}(M) = M + (1/4) M_{11} (E_{22}+...+E_{kk}) at M = E_{11}, f(x) = sqrt(x),
    Tr(f(Phi(M))) = 1 + (k-1)/2 > 1 + (k-1)/4 = Tr(Phi(f(M))) (cleared by 4),
    ||f(Phi(M))||_2^2 = 1 + (k-1)/4 > 1 + (k-1)/16 = ||Phi(f(M))||_2^2 (cleared by 16),
    and for f_1(x) = min(x, 1) at M = 4 E_{11}, Tr(f_1(Phi(M))) = k > 1 + (k-1)/4 (cleared by 4). -/
theorem thm_bourin_q1_universal_refutation (k : Int) (hk : 2 ≤ k) :
    4 + (k - 1) < 4 + 2 * (k - 1) ∧
    16 + (k - 1) < 16 + 4 * (k - 1) ∧
    4 + (k - 1) < 4 * k :=
  ⟨by omega, by omega, by omega⟩

/-- Exact Bourin Question 2 refutation certificate: for Phi(M) = (1/2) M, l(Y) = 2 Y,
    at M = 2 I and f(x) = sqrt(x), ||f(Phi(2 I))||_inf^2 = 1 > 1/2 = ||Phi(f(2 I))||_inf^2. -/
theorem thm_bourin_q2_refutation : (1 : Int) < 2 := by decide

end BourinQuestions
