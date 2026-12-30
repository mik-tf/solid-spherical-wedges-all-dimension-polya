import SphericalWedgesAllD.Basic
import SphericalWedgesAllD.NeumannProduct

/-!
Small-frequency (`0 < z <= 7`) radial power-trial identities, monotonicity
polynomials `d * T'(L) * P(L) - 2 * T(L) * P'(L) > 0`, and rational endpoint
certificates for `d = 4, 5, 6`.
-/
namespace SphericalWedgesAllD
open Lean.Grind

theorem radial_trial_quotient_identity_all_d (d : Nat) (hd : 3 ≤ d) (l : Rat) (hl : 0 ≤ l) :
    (l * l + l * (l + (d : Rat) - 2)) / (2 * l + (d : Rat) - 2) * (2 * l + (d : Rat)) =
      l * (2 * l + (d : Rat)) := by
  have hd3 : (3 : Rat) ≤ (d : Rat) := by exact_mod_cast hd
  have hpos : 0 < 2 * l + (d : Rat) - 2 := by grind
  have hne : 2 * l + (d : Rat) - 2 ≠ 0 := by grind
  have h1 : (l * l + l * (l + (d : Rat) - 2)) / (2 * l + (d : Rat) - 2) = l := by
    rw [Rat.div_def]
    have hinv : (2 * l + (d : Rat) - 2) * (2 * l + (d : Rat) - 2)⁻¹ = 1 :=
      Rat.mul_inv_cancel (2 * l + (d : Rat) - 2) hne
    grind
  rw [h1]

def mono_poly_d4 (L : Rat) : Rat :=
  4 * (4 * L + 4) * P_prod 3 L -
    2 * (L * (2 * L + 4)) * ((L + 1) * (L + 2) + L * (L + 2) + L * (L + 1))

def mono_poly_d5 (L : Rat) : Rat :=
  5 * (4 * L + 5) * P_prod 4 L -
    2 * (L * (2 * L + 5)) *
      ((L + 1) * (L + 2) * (L + 3) + L * (L + 2) * (L + 3) +
       L * (L + 1) * (L + 3) + L * (L + 1) * (L + 2))

def mono_poly_d6 (L : Rat) : Rat :=
  6 * (4 * L + 6) * P_prod 5 L -
    2 * (L * (2 * L + 6)) *
      ((L + 1) * (L + 2) * (L + 3) * (L + 4) +
       L * (L + 2) * (L + 3) * (L + 4) +
       L * (L + 1) * (L + 3) * (L + 4) +
       L * (L + 1) * (L + 2) * (L + 4) +
       L * (L + 1) * (L + 2) * (L + 3))

theorem mono_poly_d4_eq (L : Rat) :
    mono_poly_d4 L = 4 * L ^ 4 + 16 * L ^ 3 + 24 * L ^ 2 + 16 * L := by
  dsimp [mono_poly_d4, P_prod]
  grind

theorem mono_poly_d5_eq (L : Rat) :
    mono_poly_d5 L = 4 * L ^ 5 + 33 * L ^ 4 + 102 * L ^ 3 + 151 * L ^ 2 + 90 * L := by
  dsimp [mono_poly_d5, P_prod]
  grind

theorem mono_poly_d6_eq (L : Rat) :
    mono_poly_d6 L =
      4 * L ^ 6 + 56 * L ^ 5 + 300 * L ^ 4 + 800 * L ^ 3 + 1080 * L ^ 2 + 576 * L := by
  dsimp [mono_poly_d6, P_prod]
  grind

theorem mono_poly_d4_pos (L : Rat) (hL : 0 < L) : 0 < mono_poly_d4 L := by
  rw [mono_poly_d4_eq]
  have h2 : 0 ≤ L ^ 2 := pow_nonneg (by grind) 2
  have h3 : 0 ≤ L ^ 3 := pow_nonneg (by grind) 3
  have h4 : 0 ≤ L ^ 4 := pow_nonneg (by grind) 4
  grind

theorem mono_poly_d5_pos (L : Rat) (hL : 0 < L) : 0 < mono_poly_d5 L := by
  rw [mono_poly_d5_eq]
  have h2 : 0 ≤ L ^ 2 := pow_nonneg (by grind) 2
  have h3 : 0 ≤ L ^ 3 := pow_nonneg (by grind) 3
  have h4 : 0 ≤ L ^ 4 := pow_nonneg (by grind) 4
  have h5 : 0 ≤ L ^ 5 := pow_nonneg (by grind) 5
  grind

theorem mono_poly_d6_pos (L : Rat) (hL : 0 < L) : 0 < mono_poly_d6 L := by
  rw [mono_poly_d6_eq]
  have h2 : 0 ≤ L ^ 2 := pow_nonneg (by grind) 2
  have h3 : 0 ≤ L ^ 3 := pow_nonneg (by grind) 3
  have h4 : 0 ≤ L ^ 4 := pow_nonneg (by grind) 4
  have h5 : 0 ≤ L ^ 5 := pow_nonneg (by grind) 5
  have h6 : 0 ≤ L ^ 6 := pow_nonneg (by grind) 6
  grind

theorem small_z_L_ub_d4 (z L : Rat) (_hz : 0 < z) (hz7 : z ≤ 7)
    (hLz : L * (2 * L + 4) = z * z) : L < 41 / 10 := by
  by_cases hlt : L < 41 / 10
  · exact hlt
  · have h1 : (41 / 10 : Rat) * (2 * (41 / 10) + 4) ≤ L * (2 * L + 4) := by
      have := mul_nonneg (by grind : 0 ≤ L - 41 / 10) (by grind : 0 ≤ 2 * L + 2 * (41 / 10) + 4)
      grind
    have hz2 : z * z ≤ 49 := by
      have := mul_nonneg (by grind : 0 ≤ 7 - z) (by grind : 0 ≤ 7 + z)
      grind
    grind

theorem small_z_L_ub_d5 (z L : Rat) (_hz : 0 < z) (hz7 : z ≤ 7)
    (hLz : L * (2 * L + 5) = z * z) : L < 39 / 10 := by
  by_cases hlt : L < 39 / 10
  · exact hlt
  · have h1 : (39 / 10 : Rat) * (2 * (39 / 10) + 5) ≤ L * (2 * L + 5) := by
      have := mul_nonneg (by grind : 0 ≤ L - 39 / 10) (by grind : 0 ≤ 2 * L + 2 * (39 / 10) + 5)
      grind
    have hz2 : z * z ≤ 49 := by
      have := mul_nonneg (by grind : 0 ≤ 7 - z) (by grind : 0 ≤ 7 + z)
      grind
    grind

theorem small_z_L_ub_d6 (z L : Rat) (_hz : 0 < z) (hz7 : z ≤ 7)
    (hLz : L * (2 * L + 6) = z * z) : L < 37 / 10 := by
  by_cases hlt : L < 37 / 10
  · exact hlt
  · have h1 : (37 / 10 : Rat) * (2 * (37 / 10) + 6) ≤ L * (2 * L + 6) := by
      have := mul_nonneg (by grind : 0 ≤ L - 37 / 10) (by grind : 0 ≤ 2 * L + 2 * (37 / 10) + 6)
      grind
    have hz2 : z * z ≤ 49 := by
      have := mul_nonneg (by grind : 0 ≤ 7 - z) (by grind : 0 ≤ 7 + z)
      grind
    grind

theorem neumann_small_z_bound_d4 (z L : Rat) (hz : 0 < z) (hL0 : 0 < L)
    (hLz : L * (2 * L + 4) = z * z)
    (hL_mono : P_prod 3 (41 / 10) ^ 2 / ((41 / 10 : Rat) * (2 * (41 / 10) + 4)) ^ 4 ≤
      P_prod 3 L ^ 2 / (L * (2 * L + 4)) ^ 4) :
    (3 / 64 : Rat) ^ 2 < P_prod 3 L ^ 2 / (z ^ 4) ^ 2 := by
  have hT_pos : 0 < L * (2 * L + 4) := rat_mul_pos hL0 (by grind)
  have hT4_pos : 0 < (L * (2 * L + 4)) ^ 4 := rat_pow_pos hT_pos 4
  have hT4_ne : (L * (2 * L + 4)) ^ 4 ≠ 0 := fun h => by rw [h] at hT4_pos; grind
  have hz8_pos : 0 < (z ^ 4) ^ 2 := rat_pow_pos (rat_pow_pos hz 4) 2
  have hz8_ne : (z ^ 4) ^ 2 ≠ 0 := fun h => by rw [h] at hz8_pos; grind
  have heq : P_prod 3 L ^ 2 / (z ^ 4) ^ 2 = P_prod 3 L ^ 2 / (L * (2 * L + 4)) ^ 4 := by
    apply rat_div_eq_div hz8_ne hT4_ne
    have hz_eq : (z ^ 4) ^ 2 = (z * z) ^ 4 := by grind
    rw [hz_eq, ← hLz]
  have hend : (3 / 64 : Rat) ^ 2 <
      P_prod 3 (41 / 10) ^ 2 / ((41 / 10 : Rat) * (2 * (41 / 10) + 4)) ^ 4 := by
    dsimp [P_prod]
    grind
  rw [← heq] at hL_mono
  exact rat_lt_of_lt_of_le hend hL_mono

theorem neumann_small_z_bound_d5 (pi z L : Rat) (hpi : 3 < pi) (hz : 0 < z) (hL0 : 0 < L)
    (hLz : L * (2 * L + 5) = z * z)
    (hL_mono : P_prod 4 (39 / 10) ^ 2 / ((39 / 10 : Rat) * (2 * (39 / 10) + 5)) ^ 5 ≤
      P_prod 4 L ^ 2 / (L * (2 * L + 5)) ^ 5) :
    (8 / (75 * pi)) ^ 2 < P_prod 4 L ^ 2 / (z ^ 5) ^ 2 := by
  have hpi2 : 9 < pi * pi := by
    have := rat_mul_pos (by grind : 0 < pi - 3) (by grind : 0 < pi + 3)
    grind
  have h75pi_pos : 0 < (75 * pi) * (75 * pi) :=
    rat_mul_pos (by grind : 0 < 75 * pi) (by grind : 0 < 75 * pi)
  have h75pi_ne : (75 * pi) * (75 * pi) ≠ 0 := by grind
  have hpi_ub : (8 / (75 * pi)) ^ 2 < (8 / 225 : Rat) ^ 2 := by
    have hmul : ((8 / 225 : Rat) ^ 2 - (8 / (75 * pi)) ^ 2) * (50625 * (pi * pi)) =
        64 * (pi * pi - 9) := by
      have hinv : ((75 * pi) * (75 * pi)) * ((75 * pi) * (75 * pi))⁻¹ = 1 :=
        Rat.mul_inv_cancel _ h75pi_ne
      rw [Rat.div_def]
      grind
    have hden_pos : 0 < 50625 * (pi * pi) :=
      rat_mul_pos (by grind : (0 : Rat) < 50625) (rat_mul_pos (by grind : 0 < pi) (by grind : 0 < pi))
    by_cases hle : (8 / 225 : Rat) ^ 2 ≤ (8 / (75 * pi)) ^ 2
    · have hdiff : 0 ≤ (8 / (75 * pi)) ^ 2 - (8 / 225 : Rat) ^ 2 := by grind
      have hnp : ((8 / 225 : Rat) ^ 2 - (8 / (75 * pi)) ^ 2) * (50625 * (pi * pi)) ≤ 0 := by
        have := mul_nonneg hdiff (by grind : 0 ≤ 50625 * (pi * pi))
        grind
      grind
    · grind
  have hT_pos : 0 < L * (2 * L + 5) := rat_mul_pos hL0 (by grind)
  have hT5_pos : 0 < (L * (2 * L + 5)) ^ 5 := rat_pow_pos hT_pos 5
  have hT5_ne : (L * (2 * L + 5)) ^ 5 ≠ 0 := fun h => by rw [h] at hT5_pos; grind
  have hz10_pos : 0 < (z ^ 5) ^ 2 := rat_pow_pos (rat_pow_pos hz 5) 2
  have hz10_ne : (z ^ 5) ^ 2 ≠ 0 := fun h => by rw [h] at hz10_pos; grind
  have heq : P_prod 4 L ^ 2 / (z ^ 5) ^ 2 = P_prod 4 L ^ 2 / (L * (2 * L + 5)) ^ 5 := by
    apply rat_div_eq_div hz10_ne hT5_ne
    have hz_eq : (z ^ 5) ^ 2 = (z * z) ^ 5 := by grind
    rw [hz_eq, ← hLz]
  have hend : (8 / 225 : Rat) ^ 2 <
      P_prod 4 (39 / 10) ^ 2 / ((39 / 10 : Rat) * (2 * (39 / 10) + 5)) ^ 5 := by
    dsimp [P_prod]
    grind
  rw [← heq] at hL_mono
  exact rat_lt_trans hpi_ub (rat_lt_of_lt_of_le hend hL_mono)

theorem neumann_small_z_bound_d6 (z L : Rat) (hz : 0 < z) (hL0 : 0 < L)
    (hLz : L * (2 * L + 6) = z * z)
    (hL_mono : P_prod 5 (37 / 10) ^ 2 / ((37 / 10 : Rat) * (2 * (37 / 10) + 6)) ^ 6 ≤
      P_prod 5 L ^ 2 / (L * (2 * L + 6)) ^ 6) :
    (5 / 192 : Rat) ^ 2 < P_prod 5 L ^ 2 / (z ^ 6) ^ 2 := by
  have hT_pos : 0 < L * (2 * L + 6) := rat_mul_pos hL0 (by grind)
  have hT6_pos : 0 < (L * (2 * L + 6)) ^ 6 := rat_pow_pos hT_pos 6
  have hT6_ne : (L * (2 * L + 6)) ^ 6 ≠ 0 := fun h => by rw [h] at hT6_pos; grind
  have hz12_pos : 0 < (z ^ 6) ^ 2 := rat_pow_pos (rat_pow_pos hz 6) 2
  have hz12_ne : (z ^ 6) ^ 2 ≠ 0 := fun h => by rw [h] at hz12_pos; grind
  have heq : P_prod 5 L ^ 2 / (z ^ 6) ^ 2 = P_prod 5 L ^ 2 / (L * (2 * L + 6)) ^ 6 := by
    apply rat_div_eq_div hz12_ne hT6_ne
    have hz_eq : (z ^ 6) ^ 2 = (z * z) ^ 6 := by grind
    rw [hz_eq, ← hLz]
  have hend : (5 / 192 : Rat) ^ 2 <
      P_prod 5 (37 / 10) ^ 2 / ((37 / 10 : Rat) * (2 * (37 / 10) + 6)) ^ 6 := by
    dsimp [P_prod]
    grind
  rw [← heq] at hL_mono
  exact rat_lt_of_lt_of_le hend hL_mono

end SphericalWedgesAllD
