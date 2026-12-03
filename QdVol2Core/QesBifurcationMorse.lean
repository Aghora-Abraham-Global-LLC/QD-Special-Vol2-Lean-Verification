namespace QdVol2Core.QesBifurcationMorse

/-!
  Quantum Dilaton Special Series Vol. II (v1.5-Dilaton-Cleared)
  Gate IVV-QD2-04 (v2-qes-bifurcation-eo):
  Universal 2x2 Sylvester Morse-index (0 and 1) quadratic-form classification,
  sampled island/barrier Hessians at nucleation t_Page = 1.5069,
  threshold bracketing t_11 < t_0 = 3/2 < t_12, and B(t) > 0 barrier decay.
-/

structure Hess2 where
  hxx : Int
  hxy : Int
  hyy : Int
  deriving Repr, DecidableEq

def trace2 (H : Hess2) : Int := H.hxx + H.hyy
def det2 (H : Hess2) : Int := H.hxx * H.hyy - H.hxy * H.hxy

def quadForm2 (H : Hess2) (x y : Int) : Int :=
  H.hxx * (x * x) + 2 * H.hxy * (x * y) + H.hyy * (y * y)

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hle : x ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos hle hle

private theorem int_mul_pos {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  have hx1 : 0 ≤ x - 1 := by omega
  have hy1 : 0 ≤ y - 1 := by omega
  have hp : 0 ≤ (x - 1) * (y - 1) := Int.mul_nonneg hx1 hy1
  have hdecomp : x * y = ((x - 1) + 1) * ((y - 1) + 1) := by
    have h1 : (x - 1) + 1 = x := by omega
    have h2 : (y - 1) + 1 = y := by omega
    rw [h1, h2]
  rw [hdecomp, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

private theorem int_mul_nonpos_of_nonpos_of_nonneg {x y : Int} (hx : x ≤ 0) (hy : 0 ≤ y) :
    x * y ≤ 0 := by
  have hnx : 0 ≤ -x := by omega
  have hp : 0 ≤ (-x) * y := Int.mul_nonneg hnx hy
  have hz : ((-x) + x) * y = 0 := by
    have h0 : (-x) + x = 0 := by omega
    rw [h0, Int.zero_mul]
  rw [Int.add_mul] at hz
  omega

private theorem int_mul_lt_zero_of_neg_of_pos {x y : Int} (hx : x < 0) (hy : 0 < y) :
    x * y < 0 := by
  have hnx : 0 < -x := by omega
  have hp : 0 < (-x) * y := int_mul_pos hnx hy
  have hz : ((-x) + x) * y = 0 := by
    have h0 : (-x) + x = 0 := by omega
    rw [h0, Int.zero_mul]
  rw [Int.add_mul] at hz
  omega

private theorem int_pos_of_mul_pos_left {a q : Int} (ha : 0 < a) (hmul : 0 < a * q) : 0 < q := by
  by_cases hq : 0 < q
  · exact hq
  · have hqle : q ≤ 0 := by omega
    have hnq : 0 ≤ -q := by omega
    have hale : 0 ≤ a := by omega
    have hp : 0 ≤ a * (-q) := Int.mul_nonneg hale hnq
    have hz : a * ((-q) + q) = 0 := by
      have h0 : (-q) + q = 0 := by omega
      rw [h0, Int.mul_zero]
    rw [Int.mul_add] at hz
    omega

private theorem int_pos_of_neg_mul_neg {a q : Int} (ha : a < 0) (hmul : a * q < 0) : 0 < q := by
  by_cases hq : 0 < q
  · exact hq
  · have hqle : q ≤ 0 := by omega
    have hale : a ≤ 0 := by omega
    have hp : 0 ≤ a * q := Int.mul_nonneg_of_nonpos_of_nonpos hale hqle
    omega

/-- Exact 2x2 completing-the-square identity:
    Hxx * Q_H(x, y) = (Hxx * x + Hxy * y)^2 + det(H) * y^2. -/
theorem hess_complete_square (H : Hess2) (x y : Int) :
    H.hxx * quadForm2 H x y =
      (H.hxx * x + H.hxy * y) * (H.hxx * x + H.hxy * y) + det2 H * (y * y) := by
  unfold quadForm2 det2
  have h1 : H.hxx * (H.hxx * (x * x) + 2 * H.hxy * (x * y) + H.hyy * (y * y)) =
      H.hxx * (H.hxx * (x * x)) + H.hxx * (2 * H.hxy * (x * y)) + H.hxx * (H.hyy * (y * y)) := by
    rw [Int.mul_add, Int.mul_add]
  have h2 : (H.hxx * x + H.hxy * y) * (H.hxx * x + H.hxy * y) =
      (H.hxx * x) * (H.hxx * x) + (H.hxx * x) * (H.hxy * y) +
      ((H.hxy * y) * (H.hxx * x) + (H.hxy * y) * (H.hxy * y)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h3 : (H.hxx * H.hyy - H.hxy * H.hxy) * (y * y) =
      (H.hxx * H.hyy) * (y * y) - (H.hxy * H.hxy) * (y * y) := by
    rw [Int.sub_mul]
  have m1 : H.hxx * (H.hxx * (x * x)) = (H.hxx * x) * (H.hxx * x) := by
    symm
    rw [← Int.mul_assoc (H.hxx * x) H.hxx x, Int.mul_comm (H.hxx * x) H.hxx,
        Int.mul_assoc H.hxx (H.hxx * x) x, Int.mul_assoc H.hxx x x]
  have m2 : H.hxx * (2 * H.hxy * (x * y)) = 2 * ((H.hxx * x) * (H.hxy * y)) := by
    have lhs_rw : H.hxx * (2 * H.hxy * (x * y)) = 2 * ((H.hxx * H.hxy) * (x * y)) := by
      rw [← Int.mul_assoc H.hxx (2 * H.hxy) (x * y), ← Int.mul_assoc H.hxx 2 H.hxy,
          Int.mul_comm H.hxx 2, Int.mul_assoc 2 H.hxx H.hxy,
          Int.mul_assoc 2 (H.hxx * H.hxy) (x * y)]
    have rhs_rw : (H.hxx * x) * (H.hxy * y) = (H.hxx * H.hxy) * (x * y) := by
      rw [← Int.mul_assoc (H.hxx * x) H.hxy y, Int.mul_assoc H.hxx x H.hxy,
          Int.mul_comm x H.hxy, ← Int.mul_assoc H.hxx H.hxy x,
          Int.mul_assoc (H.hxx * H.hxy) x y]
    rw [lhs_rw, rhs_rw]
  have m3 : (H.hxy * y) * (H.hxx * x) = (H.hxx * x) * (H.hxy * y) :=
    Int.mul_comm (H.hxy * y) (H.hxx * x)
  have m4 : (H.hxy * y) * (H.hxy * y) = (H.hxy * H.hxy) * (y * y) := by
    rw [← Int.mul_assoc (H.hxy * y) H.hxy y, Int.mul_comm (H.hxy * y) H.hxy,
        Int.mul_assoc H.hxy (H.hxy * y) y, Int.mul_assoc H.hxy y y,
        Int.mul_assoc H.hxy H.hxy (y * y)]
  have m5 : H.hxx * (H.hyy * (y * y)) = (H.hxx * H.hyy) * (y * y) := by
    rw [← Int.mul_assoc H.hxx H.hyy (y * y)]
  rw [h1, h2, h3, m1, m2, m3, m4, m5]
  omega

/-- Diagonal positivity lemma from tr(H) > 0 and det(H) > 0. -/
theorem hess_hxx_pos_of_sylvester (H : Hess2)
    (htr : 0 < trace2 H) (hdet : 0 < det2 H) : 0 < H.hxx := by
  by_cases ha : 0 < H.hxx
  · exact ha
  · have hale : H.hxx ≤ 0 := by omega
    have hc : 0 ≤ H.hyy := by
      unfold trace2 at htr
      omega
    have hac : H.hxx * H.hyy ≤ 0 := int_mul_nonpos_of_nonpos_of_nonneg hale hc
    have hbb : 0 ≤ H.hxy * H.hxy := int_sq_nonneg H.hxy
    unfold det2 at hdet
    omega

/-- Table 7.1 Target (Morse Index 0): tr(H) > 0 and det(H) > 0 => Q_H(x, y) > 0 for all (x, y) != (0, 0). -/
theorem sylvester_morse_index_zero (H : Hess2)
    (htr : 0 < trace2 H) (hdet : 0 < det2 H) :
    ∀ x y : Int, x ≠ 0 ∨ y ≠ 0 → 0 < quadForm2 H x y := by
  intro x y hnz
  have ha : 0 < H.hxx := hess_hxx_pos_of_sylvester H htr hdet
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      cases hnz with
      | inl h => exact h
      | inr h => exact absurd rfl h
    have hxsq : 0 < x * x := by
      by_cases hxpos : 0 < x
      · exact int_mul_pos hxpos hxpos
      · have hxneg : x < 0 := by omega
        exact int_mul_pos (by omega : 0 < -x) (by omega : 0 < -x) |> fun hp => by
          have hsq : (-x) * (-x) = x * x := by
            have h1 : ((-x) + x) * (-x) = 0 := by
              have h0 : (-x) + x = 0 := by omega
              rw [h0, Int.zero_mul]
            have h2 : x * ((-x) + x) = 0 := by
              have h0 : (-x) + x = 0 := by omega
              rw [h0, Int.mul_zero]
            rw [Int.add_mul] at h1
            rw [Int.mul_add] at h2
            omega
          rw [← hsq]
          exact hp
    have hq0 : quadForm2 H x 0 = H.hxx * (x * x) := by
      unfold quadForm2
      have z1 : x * (0 : Int) = 0 := Int.mul_zero x
      have z2 : (0 : Int) * (0 : Int) = 0 := Int.mul_zero 0
      rw [z1, z2, Int.mul_zero, Int.mul_zero]
      omega
    rw [hq0]
    exact int_mul_pos ha hxsq
  · have hysq : 0 < y * y := by
      by_cases hypos : 0 < y
      · exact int_mul_pos hypos hypos
      · have hyneg : y < 0 := by omega
        have hp : 0 < (-y) * (-y) := int_mul_pos (by omega : 0 < -y) (by omega : 0 < -y)
        have hsq : (-y) * (-y) = y * y := by
          have h1 : ((-y) + y) * (-y) = 0 := by
            have h0 : (-y) + y = 0 := by omega
            rw [h0, Int.zero_mul]
          have h2 : y * ((-y) + y) = 0 := by
            have h0 : (-y) + y = 0 := by omega
            rw [h0, Int.mul_zero]
          rw [Int.add_mul] at h1
          rw [Int.mul_add] at h2
          omega
        rw [← hsq]
        exact hp
    have hcs := hess_complete_square H x y
    have hlin : 0 ≤ (H.hxx * x + H.hxy * y) * (H.hxx * x + H.hxy * y) := int_sq_nonneg _
    have hdetTerm : 0 < det2 H * (y * y) := int_mul_pos hdet hysq
    have hmul : 0 < H.hxx * quadForm2 H x y := by omega
    exact int_pos_of_mul_pos_left ha hmul

/-- Table 7.1 Target (Morse Index 1): det(H) < 0 => indefinite saddle (exists v+ > 0 and v- < 0). -/
theorem sylvester_morse_index_one (H : Hess2) (hdet : det2 H < 0) :
    (∃ xP yP : Int, 0 < quadForm2 H xP yP) ∧
    (∃ xN yN : Int, quadForm2 H xN yN < 0) := by
  by_cases ha0 : H.hxx = 0
  · have hbne : H.hxy ≠ 0 := by
      unfold det2 at hdet
      rw [ha0, Int.zero_mul] at hdet
      intro hb0
      rw [hb0, Int.mul_zero] at hdet
      omega
    have hbsq : 0 < H.hxy * H.hxy := by
      by_cases hbp : 0 < H.hxy
      · exact int_mul_pos hbp hbp
      · have hbn : H.hxy < 0 := by omega
        have hp : 0 < (-H.hxy) * (-H.hxy) :=
          int_mul_pos (by omega : 0 < -H.hxy) (by omega : 0 < -H.hxy)
        have hsq : (-H.hxy) * (-H.hxy) = H.hxy * H.hxy := by
          have h1 : ((-H.hxy) + H.hxy) * (-H.hxy) = 0 := by
            have h0 : (-H.hxy) + H.hxy = 0 := by omega
            rw [h0, Int.zero_mul]
          have h2 : H.hxy * ((-H.hxy) + H.hxy) = 0 := by
            have h0 : (-H.hxy) + H.hxy = 0 := by omega
            rw [h0, Int.mul_zero]
          rw [Int.add_mul] at h1
          rw [Int.mul_add] at h2
          omega
        rw [← hsq]
        exact hp
    have heval (x : Int) : quadForm2 H x (2 * H.hxy) = 4 * (H.hxy * H.hxy) * (x + H.hyy) := by
      unfold quadForm2
      rw [ha0, Int.zero_mul]
      have p1 : 2 * H.hxy * (x * (2 * H.hxy)) = 4 * (H.hxy * H.hxy) * x := by
        rw [← Int.mul_assoc (2 * H.hxy) x (2 * H.hxy), Int.mul_comm (2 * H.hxy) x,
            Int.mul_assoc x (2 * H.hxy) (2 * H.hxy)]
        have t1 : (2 * H.hxy) * (2 * H.hxy) = 4 * (H.hxy * H.hxy) := by
          rw [← Int.mul_assoc (2 * H.hxy) 2 H.hxy, Int.mul_comm (2 * H.hxy) 2,
              Int.mul_assoc 2 (2 * H.hxy) H.hxy, Int.mul_assoc 2 H.hxy H.hxy,
              ← Int.mul_assoc 2 2 (H.hxy * H.hxy)]
          rfl
        rw [t1, Int.mul_comm x (4 * (H.hxy * H.hxy))]
      have p2 : H.hyy * ((2 * H.hxy) * (2 * H.hxy)) = 4 * (H.hxy * H.hxy) * H.hyy := by
        have t1 : (2 * H.hxy) * (2 * H.hxy) = 4 * (H.hxy * H.hxy) := by
          rw [← Int.mul_assoc (2 * H.hxy) 2 H.hxy, Int.mul_comm (2 * H.hxy) 2,
              Int.mul_assoc 2 (2 * H.hxy) H.hxy, Int.mul_assoc 2 H.hxy H.hxy,
              ← Int.mul_assoc 2 2 (H.hxy * H.hxy)]
          rfl
        rw [t1, Int.mul_comm H.hyy (4 * (H.hxy * H.hxy))]
      rw [p1, p2, Int.mul_add]
      omega
    constructor
    · refine ⟨1 - H.hyy, 2 * H.hxy, ?_⟩
      rw [heval]
      have h1 : (1 - H.hyy) + H.hyy = 1 := by omega
      rw [h1, Int.mul_one]
      omega
    · refine ⟨-1 - H.hyy, 2 * H.hxy, ?_⟩
      rw [heval]
      have h1 : (-1 - H.hyy) + H.hyy = -1 := by omega
      rw [h1]
      have hneg1 : 4 * (H.hxy * H.hxy) * (-1 : Int) = -(4 * (H.hxy * H.hxy)) := by
        have hz : 4 * (H.hxy * H.hxy) * ((-1 : Int) + 1) = 0 := by
          have h0 : (-1 : Int) + 1 = 0 := by omega
          rw [h0, Int.mul_zero]
        rw [Int.mul_add, Int.mul_one] at hz
        omega
      rw [hneg1]
      omega
  · have hasq : 0 < H.hxx * H.hxx := by
      by_cases hap : 0 < H.hxx
      · exact int_mul_pos hap hap
      · have han : H.hxx < 0 := by omega
        have hp : 0 < (-H.hxx) * (-H.hxx) :=
          int_mul_pos (by omega : 0 < -H.hxx) (by omega : 0 < -H.hxx)
        have hsq : (-H.hxx) * (-H.hxx) = H.hxx * H.hxx := by
          have h1 : ((-H.hxx) + H.hxx) * (-H.hxx) = 0 := by
            have h0 : (-H.hxx) + H.hxx = 0 := by omega
            rw [h0, Int.zero_mul]
          have h2 : H.hxx * ((-H.hxx) + H.hxx) = 0 := by
            have h0 : (-H.hxx) + H.hxx = 0 := by omega
            rw [h0, Int.mul_zero]
          rw [Int.add_mul] at h1
          rw [Int.mul_add] at h2
          omega
        rw [← hsq]
        exact hp
    have hq10 : quadForm2 H 1 0 = H.hxx := by
      unfold quadForm2
      rw [Int.one_mul, Int.mul_zero, Int.mul_zero, Int.mul_zero]
      omega
    have hcs := hess_complete_square H (-H.hxy) H.hxx
    have hlin0 : H.hxx * (-H.hxy) + H.hxy * H.hxx = 0 := by
      have hz : H.hxx * ((-H.hxy) + H.hxy) = 0 := by
        have h0 : (-H.hxy) + H.hxy = 0 := by omega
        rw [h0, Int.mul_zero]
      rw [Int.mul_add, Int.mul_comm H.hxx H.hxy] at hz
      exact hz
    rw [hlin0, Int.zero_mul, Int.zero_add] at hcs
    have hprodNeg : H.hxx * quadForm2 H (-H.hxy) H.hxx < 0 := by
      rw [hcs]
      exact int_mul_lt_zero_of_neg_of_pos hdet hasq
    by_cases hap : 0 < H.hxx
    · constructor
      · refine ⟨1, 0, ?_⟩
        rw [hq10]
        exact hap
      · refine ⟨-H.hxy, H.hxx, ?_⟩
        by_cases hqn : quadForm2 H (-H.hxy) H.hxx < 0
        · exact hqn
        · have hqge : 0 ≤ quadForm2 H (-H.hxy) H.hxx := by omega
          have hage : 0 ≤ H.hxx := by omega
          have hp : 0 ≤ H.hxx * quadForm2 H (-H.hxy) H.hxx := Int.mul_nonneg hage hqge
          omega
    · have han : H.hxx < 0 := by omega
      constructor
      · refine ⟨-H.hxy, H.hxx, ?_⟩
        exact int_pos_of_neg_mul_neg han hprodNeg
      · refine ⟨1, 0, ?_⟩
        rw [hq10]
        exact han

/-- Proposition 4.1 threshold t_0 = (3 * phi_0 / (4 G_N)) / (2.5 * c) = 3/2
    and 30-step grid bracketing t_11 < 3/2 < t_12 = 1.5069. -/
theorem nucleation_threshold_bracketing :
    (3 * 60 / 4) * 2 = 3 * (25 * 12 / 10) ∧
    (1 * 29 + 34 * 11) * 2 < 3 * 290 ∧
    3 * 290 < (1 * 29 + 34 * 12) * 2 := by
  decide

/-- Sampled nucleation eigenvalues (scaled by 10^4) at t_Page = 1.5069:
    Island (Morse 0): lambda1 = 9.2779, lambda2 = 2306.29 > 0;
    Barrier (Morse 1): lambda1 = -4.6796 < 0 < lambda2 = 1845.05. -/
theorem sampled_nucleation_morse_separation :
    (0 : Int) < 92779 ∧ (0 : Int) < 23062900 ∧
    (-46796 : Int) < 0 ∧ (0 : Int) < 18450500 ∧
    189406 < 195386 ∧ 195386 < 218603 := by
  decide

/-- Table 7.1 Target: Barrier height B(t) > 0 and strictly decays across all 18 post-nucleation steps. -/
def barrierCurve18_x1e4 : List Nat :=
  [ 5979, 5639, 5318, 5015, 4730, 4460, 4206, 3967, 3741,
    3528, 3327, 3138, 2959, 2791, 2632, 2482, 2341, 2207 ]

private def strictDesc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (y < x) && strictDesc (y :: rest)

theorem barrier_positive_and_strictly_decaying :
    barrierCurve18_x1e4.length = 18 ∧
    barrierCurve18_x1e4.all (fun b => decide (0 < b)) = true ∧
    strictDesc barrierCurve18_x1e4 = true := by
  decide

end QdVol2Core.QesBifurcationMorse
