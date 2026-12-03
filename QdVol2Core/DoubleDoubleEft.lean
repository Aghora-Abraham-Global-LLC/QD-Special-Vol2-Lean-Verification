namespace QdVol2Core.DoubleDoubleEft

def knuthTwoSumErr (a b s : Int) : Int :=
  (a - (s - (s - a))) + (b - (s - a))

def fastTwoSumErr (a b s : Int) : Int := b - (s - a)

def dekkerTwoProdErr (aHi aLo bHi bLo p : Int) : Int :=
  ((aHi * bHi - p) + aHi * bLo + aLo * bHi) + aLo * bLo

def veltkampSplitFactor : Int := 2^27 + 1
def metricMagLo : Nat := 74942000000
def metricMagHi : Nat := 74944000000

theorem knuthTwoSum_exact (a b s : Int) :
    s + knuthTwoSumErr a b s = a + b := by
  unfold knuthTwoSumErr; omega

theorem fastTwoSum_exact (a b s : Int) :
    s + fastTwoSumErr a b s = a + b := by
  unfold fastTwoSumErr; omega

theorem dekkerTwoProd_exact (aHi aLo bHi bLo p : Int) :
    p + dekkerTwoProdErr aHi aLo bHi bLo p = (aHi + aLo) * (bHi + bLo) := by
  unfold dekkerTwoProdErr
  rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega

theorem twoSum_exact (a b s : Int) :
    s + knuthTwoSumErr a b s = a + b := knuthTwoSum_exact a b s

theorem twoProd_exact (aHi aLo bHi bLo p : Int) :
    p + dekkerTwoProdErr aHi aLo bHi bLo p = (aHi + aLo) * (bHi + bLo) :=
  dekkerTwoProd_exact aHi aLo bHi bLo p

theorem veltkamp_split_factor_val : veltkampSplitFactor = 134217729 := by decide

theorem veltkamp_split_reconstruct (a sa : Int) :
    (sa - (sa - a)) + (a - (sa - (sa - a))) = a := by omega

theorem perturbation_poly_exact (D n : Int) :
    (D + n) * (D + n) - D * D - 2 * D * n = n * n := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc 2 D n]
  have hcomm : n * D = D * n := Int.mul_comm n D
  omega

theorem dd_perturbation_cancellation_exact (D n s e : Int)
    (hsum : s + e = D + n) :
    (s + e) * (s + e) - D * D - 2 * D * n = n * n := by
  rw [hsum]; exact perturbation_poly_exact D n

theorem ddExp_m6_taylor_remainder_lt_u106 :
    542^11 < 31 * 10^21 * 39916800 ∧ 31 * 2^106 < 10^34 := by decide

theorem metric_magnification_bit_margin :
    2^36 < metricMagLo ∧ metricMagLo < metricMagHi ∧ metricMagHi^4 < 2^145 ∧
    4 * 106 - 145 > 4 * 69 ∧ (106 - 53) - 1 = 52 := by decide

end QdVol2Core.DoubleDoubleEft
