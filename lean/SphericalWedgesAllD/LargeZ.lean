import SphericalWedgesAllD.Basic
import SphericalWedgesAllD.NeumannProduct

/-!
Large-frequency (`z >= 16`) convex trapezoid surplus vs summed angular deficit
over `Rat` for `d = 4, 5, 6` (`p = 3, 4, 5`), using `3 < pi < 22/7` and
`317/50 < 16^(2/3)`.
-/
namespace SphericalWedgesAllD
open Lean.Grind

theorem neumann_trapezoid_sum_ge_all_d (F0 I int0 : Rat) (F cellInt : Nat → Rat) (M : Nat)
    (h0 : int0 ≤ (F0 + F 0) / 8)
    (hcell : ∀ j, j < M → cellInt j ≤ (F j + F (j + 1)) / 2)
    (hzero : F M = 0)
    (hI : I = int0 + sumToRat cellInt M) :
    (3 * F 0 - F0) / 8 ≤ sumToRat F M - I := by
  have htrap : sumToRat cellInt M ≤ sumToRat (fun j => (F j + F (j + 1)) / 2) M :=
    sumToRat_le M hcell
  have hhalf : sumToRat (fun j => (F j + F (j + 1)) / 2) M =
      sumToRat F M - F 0 / 2 + F M / 2 := by
    have hdiff : sumToRat (fun j => (F (j + 1) - F j) / 2) M = (F M - F 0) / 2 := by
      have hscale : sumToRat (fun j => (F (j + 1) - F j) / 2) M =
          (1 / 2 : Rat) * sumToRat (fun j => F (j + 1) - F j) M := by
        rw [← sumToRat_scale]
        apply sumToRat_congr
        intro k _
        grind
      rw [hscale, sumToRat_telescope]
      grind
    have hcombine : sumToRat (fun j => (F j + F (j + 1)) / 2) M =
        sumToRat F M + sumToRat (fun j => (F (j + 1) - F j) / 2) M := by
      rw [← sumToRat_add]
      apply sumToRat_congr
      intro k _
      grind
    rw [hcombine, hdiff]
    grind
  rw [hzero] at hhalf
  grind

theorem sumToRat_shift_first (G : Nat → Rat) (M : Nat) :
    sumToRat G (M + 1) = G 0 + sumToRat (fun j => G (j + 1)) M := by
  induction M with
  | zero => simp [sumToRat]; grind
  | succ M ih =>
    have h1 : sumToRat G (M + 2) = sumToRat G (M + 1) + G (M + 1) := rfl
    have h2 : sumToRat (fun j => G (j + 1)) (M + 1) =
        sumToRat (fun j => G (j + 1)) M + G (M + 1) := rfl
    rw [h1, ih, h2]
    grind

theorem neumann_sum_deficit_ub (G tailInt : Nat → Rat) (B0 Btail : Rat) (M : Nat) (hM : 0 < M)
    (h0 : G 0 ≤ B0)
    (hmono : ∀ j, j < M - 1 → G (j + 1) ≤ tailInt j)
    (htail : sumToRat tailInt (M - 1) ≤ Btail) :
    sumToRat G M ≤ B0 + Btail := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [sumToRat_shift_first]
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub] at hmono htail
  have hs := sumToRat_le m hmono
  grind

theorem c_cube_rational_bound (pi : Rat) (hpi : pi < 22 / 7) (hpi0 : 0 < pi) :
    9 * pi * pi / 128 < (89 / 100 : Rat) * (89 / 100) * (89 / 100) := by
  have hpi_sq : pi * pi < (22 / 7 : Rat) * (22 / 7) := by
    have h1 := mul_nonneg (by grind : 0 ≤ (22 / 7 : Rat) - pi) (by grind : 0 ≤ (22 / 7 : Rat) + pi)
    have hne : pi * pi ≠ (22 / 7 : Rat) * (22 / 7) := by
      intro heq
      have hprod : ((22 / 7 : Rat) - pi) * ((22 / 7 : Rat) + pi) = 0 := by grind
      have : (22 / 7 : Rat) - pi = 0 ∨ (22 / 7 : Rat) + pi = 0 := by grind
      grind
    grind
  have hnum : (9 : Rat) * ((22 / 7 : Rat) * (22 / 7)) / 128 <
      (89 / 100 : Rat) * (89 / 100) * (89 / 100) := by
    grind
  grind

theorem xq_ratio_lb_ge16 (z pi c z23 Xq : Rat)
    (hz : 16 ≤ z) (hpi22 : pi < 22 / 7) (hpi0 : 0 < pi)
    (hc0 : 0 ≤ c) (hc3 : c * c * c = 9 * pi * pi / 128)
    (hz23_0 : 0 ≤ z23) (hz23_3 : z23 * z23 * z23 = z * z)
    (hXq : z * (1 - c / z23) ≤ Xq) :
    (545 / 634 : Rat) * z ≤ Xq := by
  have hc_lt : c < 89 / 100 := by
    apply lt_of_cube_lt_cube hc0 (by grind)
    rw [hc3]
    exact c_cube_rational_bound pi hpi22 hpi0
  have h317 : (317 / 50 : Rat) ≤ z23 := by
    apply le_of_cube_le_cube (by grind) hz23_0
    rw [hz23_3]
    have hz2 : 256 ≤ z * z := by
      have := mul_nonneg (by grind : 0 ≤ z - 16) (by grind : 0 ≤ z + 16)
      grind
    have hnum : (317 / 50 : Rat) * (317 / 50) * (317 / 50) ≤ 256 := by grind
    grind
  have hz23_pos : 0 < z23 := by grind
  have hc_div : c / z23 ≤ 89 / 634 := by
    have hmul : c * 634 ≤ 89 * z23 := by
      have h1 : c * 634 ≤ (89 / 100 : Rat) * 634 := by grind
      have h2 : (89 / 100 : Rat) * 634 = 89 * (317 / 50 : Rat) := by grind
      have h3 : 89 * (317 / 50 : Rat) ≤ 89 * z23 := mul_le_mul_of_nonneg_left h317 (by grind)
      grind
    have hdiv1 := rat_div_le_div_of_le hz23_pos hmul
    have hz23_ne : z23 ≠ 0 := by grind
    have h634_ne : (634 : Rat) ≠ 0 := by grind
    have h1 : c * 634 / z23 = (c / z23) * 634 := by
      rw [Rat.div_def, Rat.div_def]
      grind
    have h2 : 89 * z23 / z23 = 89 := by
      rw [Rat.div_def]
      have hinv := Rat.mul_inv_cancel z23 hz23_ne
      grind
    rw [h1, h2] at hdiv1
    have hdiv2 := rat_div_le_div_of_le (by grind : (0 : Rat) < 634) hdiv1
    have h3 : (c / z23) * 634 / 634 = c / z23 := by
      rw [Rat.div_def]
      have hinv := Rat.mul_inv_cancel (634 : Rat) h634_ne
      grind
    rw [h3] at hdiv2
    exact hdiv2
  have h1c : (545 / 634 : Rat) ≤ 1 - c / z23 := by grind
  have hmul_z := mul_le_mul_of_nonneg_left h1c (by grind : 0 ≤ z)
  grind

private theorem inv_le_inv_of_pos {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : 1 / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  have hab_pos : 0 < a * b := rat_mul_pos ha hb
  have hdiff : 1 / a - 1 / b = (b - a) / (a * b) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have ha_inv : a * a⁻¹ = 1 := Rat.mul_inv_cancel a (by grind)
    have hb_inv : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
    have hab_inv : (a * b) * (a * b)⁻¹ = 1 := Rat.mul_inv_cancel (a * b) (by grind)
    have hinv_eq : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
      have := congrArg (· * (a⁻¹ * b⁻¹)) hab_inv
      grind
    rw [hinv_eq]
    grind
  have hnn : 0 ≤ (b - a) / (a * b) := rat_div_nonneg (by grind) hab_pos
  grind

private theorem inv_z_le_inv_16 {z : Rat} (hz : 16 ≤ z) : 1 / z ≤ 1 / 16 :=
  inv_le_inv_of_pos (by grind : (0 : Rat) < 16) hz

private theorem inv_z2_le_inv_256 {z : Rat} (hz : 16 ≤ z) : 1 / (z * z) ≤ 1 / 256 := by
  have hz2 : 256 ≤ z * z := by
    have := mul_nonneg (by grind : 0 ≤ z - 16) (by grind : 0 ≤ z + 16)
    grind
  exact inv_le_inv_of_pos (by grind : (0 : Rat) < 256) hz2

theorem neumann_large_z_surplus_d4 (z pi c z23 Xq : Rat)
    (hz : 16 ≤ z) (hpi22 : pi < 22 / 7) (hpi0 : 0 < pi)
    (hc0 : 0 ≤ c) (hc3 : c * c * c = 9 * pi * pi / 128)
    (hz23_0 : 0 ≤ z23) (hz23_3 : z23 * z23 * z23 = z * z)
    (hXq : z * (1 - c / z23) ≤ Xq) :
    C_p 3 * (z + (1 / 8 : Rat) * z ^ 2) < (3 * Xq ^ 3 - z ^ 3) / 8 := by
  have hlb := xq_ratio_lb_ge16 z pi c z23 Xq hz hpi22 hpi0 hc0 hc3 hz23_0 hz23_3 hXq
  have hpow3 : ((545 / 634 : Rat) * z) ^ 3 ≤ Xq ^ 3 :=
    pow_le_pow_left (by grind) hlb 3
  have hzpos : 0 < z := by grind
  have hz3_pos : 0 < z ^ 3 := rat_pow_pos hzpos 3
  have hinv_z := inv_z_le_inv_16 hz
  have hinv_z2 := inv_z2_le_inv_256 hz
  have hz_ne : z ≠ 0 := by grind
  have hz2_ne : z * z ≠ 0 := by have := rat_mul_pos hzpos hzpos; grind
  have hdef_split : C_p 3 * (z + (1 / 8 : Rat) * z ^ 2) =
      C_p 3 * (1 / (z * z) + (1 / 8 : Rat) * (1 / z)) * z ^ 3 := by
    dsimp [C_p]
    rw [Rat.div_def, Rat.div_def]
    have h1 := Rat.mul_inv_cancel z hz_ne
    have h2 := Rat.mul_inv_cancel (z * z) hz2_ne
    grind
  have hdef_ub : C_p 3 * (1 / (z * z) + (1 / 8 : Rat) * (1 / z)) ≤
      (1 : Rat) * (1 / 256 + (1 / 8 : Rat) * (1 / 16)) := by
    dsimp [C_p]
    grind
  have hsurp_num : (1 : Rat) * (1 / 256 + (1 / 8 : Rat) * (1 / 16)) <
      (3 * (545 / 634 : Rat) ^ 3 - 1) / 8 := by
    grind
  have hgap : 0 < (3 * (545 / 634 : Rat) ^ 3 - 1) / 8 -
      C_p 3 * (1 / (z * z) + (1 / 8 : Rat) * (1 / z)) := by grind
  have hsurp_z3 : C_p 3 * (1 / (z * z) + (1 / 8 : Rat) * (1 / z)) * z ^ 3 <
      ((3 * (545 / 634 : Rat) ^ 3 - 1) / 8) * z ^ 3 := by
    have hdiff := rat_mul_pos hgap hz3_pos
    grind
  have hpow3_exp : ((545 / 634 : Rat) * z) ^ 3 = (545 / 634 : Rat) ^ 3 * z ^ 3 := by grind
  grind

theorem neumann_large_z_surplus_d5 (z pi c z23 Xq : Rat)
    (hz : 16 ≤ z) (hpi3 : 3 < pi) (hpi22 : pi < 22 / 7)
    (hc0 : 0 ≤ c) (hc3 : c * c * c = 9 * pi * pi / 128)
    (hz23_0 : 0 ≤ z23) (hz23_3 : z23 * z23 * z23 = z * z)
    (hXq : z * (1 - c / z23) ≤ Xq) :
    C_p 4 * (z ^ 2 + (2 / (9 * pi)) * z ^ 3) < (3 * Xq ^ 4 - z ^ 4) / 8 := by
  have hlb := xq_ratio_lb_ge16 z pi c z23 Xq hz hpi22 (by grind) hc0 hc3 hz23_0 hz23_3 hXq
  have hpow4 : ((545 / 634 : Rat) * z) ^ 4 ≤ Xq ^ 4 :=
    pow_le_pow_left (by grind) hlb 4
  have hzpos : 0 < z := by grind
  have hz4_pos : 0 < z ^ 4 := rat_pow_pos hzpos 4
  have hpi_inv : 2 / (9 * pi) < 2 / 27 := by
    have h9p : 9 * pi ≠ 0 := by grind
    have hden : 0 < 27 * (9 * pi) := rat_mul_pos (by grind : (0 : Rat) < 27) (by grind : 0 < 9 * pi)
    have hmul : (2 / 27 - 2 / (9 * pi)) * (27 * (9 * pi)) = 18 * (pi - 3) := by
      have hinv := Rat.mul_inv_cancel (9 * pi) h9p
      rw [Rat.div_def]
      grind
    by_cases hle : 2 / (9 * pi) < 2 / 27
    · exact hle
    · have hdiff : 0 ≤ 2 / (9 * pi) - 2 / 27 := by grind
      have hnp : (2 / 27 - 2 / (9 * pi)) * (27 * (9 * pi)) ≤ 0 := by
        have := mul_nonneg hdiff (by grind : 0 ≤ 27 * (9 * pi))
        grind
      grind
  have hinv_z := inv_z_le_inv_16 hz
  have hinv_z2 := inv_z2_le_inv_256 hz
  have hz_ne : z ≠ 0 := by grind
  have hz2_ne : z * z ≠ 0 := by grind
  have hdef_split : C_p 4 * (z ^ 2 + (2 / (9 * pi)) * z ^ 3) =
      C_p 4 * (1 / (z * z) + (2 / (9 * pi)) * (1 / z)) * z ^ 4 := by
    dsimp [C_p]
    rw [Rat.div_def, Rat.div_def]
    have h1 := Rat.mul_inv_cancel z hz_ne
    have h2 := Rat.mul_inv_cancel (z * z) hz2_ne
    grind
  have hprod_ub : (2 / (9 * pi)) * (1 / z) ≤ (2 / 27 : Rat) * (1 / 16) := by
    have h1 : (2 / (9 * pi)) * (1 / z) ≤ (2 / 27 : Rat) * (1 / z) :=
      mul_le_mul_of_nonneg_right (by grind) (by have := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (by grind : 0 < z); grind)
    have h2 : (2 / 27 : Rat) * (1 / z) ≤ (2 / 27 : Rat) * (1 / 16) :=
      mul_le_mul_of_nonneg_left hinv_z (by grind)
    grind
  have hdef_ub : C_p 4 * (1 / (z * z) + (2 / (9 * pi)) * (1 / z)) ≤
      (5 / 2 : Rat) * (1 / 256 + (2 / 27 : Rat) * (1 / 16)) := by
    dsimp [C_p]
    grind
  have hsurp_num : (5 / 2 : Rat) * (1 / 256 + (2 / 27 : Rat) * (1 / 16)) <
      (3 * (545 / 634 : Rat) ^ 4 - 1) / 8 := by
    grind
  have hgap : 0 < (3 * (545 / 634 : Rat) ^ 4 - 1) / 8 -
      C_p 4 * (1 / (z * z) + (2 / (9 * pi)) * (1 / z)) := by grind
  have hsurp_z4 : C_p 4 * (1 / (z * z) + (2 / (9 * pi)) * (1 / z)) * z ^ 4 <
      ((3 * (545 / 634 : Rat) ^ 4 - 1) / 8) * z ^ 4 := by
    have hdiff := rat_mul_pos hgap hz4_pos
    grind
  have hpow4_exp : ((545 / 634 : Rat) * z) ^ 4 = (545 / 634 : Rat) ^ 4 * z ^ 4 := by grind
  grind

theorem neumann_large_z_surplus_d6 (z pi c z23 Xq : Rat)
    (hz : 16 ≤ z) (hpi22 : pi < 22 / 7) (hpi0 : 0 < pi)
    (hc0 : 0 ≤ c) (hc3 : c * c * c = 9 * pi * pi / 128)
    (hz23_0 : 0 ≤ z23) (hz23_3 : z23 * z23 * z23 = z * z)
    (hXq : z * (1 - c / z23) ≤ Xq) :
    C_p 5 * (z ^ 3 + (3 / 64 : Rat) * z ^ 4) < (3 * Xq ^ 5 - z ^ 5) / 8 := by
  have hlb := xq_ratio_lb_ge16 z pi c z23 Xq hz hpi22 hpi0 hc0 hc3 hz23_0 hz23_3 hXq
  have hpow5 : ((545 / 634 : Rat) * z) ^ 5 ≤ Xq ^ 5 :=
    pow_le_pow_left (by grind) hlb 5
  have hzpos : 0 < z := by grind
  have hz5_pos : 0 < z ^ 5 := rat_pow_pos hzpos 5
  have hinv_z := inv_z_le_inv_16 hz
  have hinv_z2 := inv_z2_le_inv_256 hz
  have hz_ne : z ≠ 0 := by grind
  have hz2_ne : z * z ≠ 0 := by grind
  have hdef_split : C_p 5 * (z ^ 3 + (3 / 64 : Rat) * z ^ 4) =
      C_p 5 * (1 / (z * z) + (3 / 64 : Rat) * (1 / z)) * z ^ 5 := by
    dsimp [C_p]
    rw [Rat.div_def, Rat.div_def]
    have h1 := Rat.mul_inv_cancel z hz_ne
    have h2 := Rat.mul_inv_cancel (z * z) hz2_ne
    grind
  have hdef_ub : C_p 5 * (1 / (z * z) + (3 / 64 : Rat) * (1 / z)) ≤
      (5 : Rat) * (1 / 256 + (3 / 64 : Rat) * (1 / 16)) := by
    dsimp [C_p]
    grind
  have hsurp_num : (5 : Rat) * (1 / 256 + (3 / 64 : Rat) * (1 / 16)) <
      (3 * (545 / 634 : Rat) ^ 5 - 1) / 8 := by
    grind
  have hgap : 0 < (3 * (545 / 634 : Rat) ^ 5 - 1) / 8 -
      C_p 5 * (1 / (z * z) + (3 / 64 : Rat) * (1 / z)) := by grind
  have hsurp_z5 : C_p 5 * (1 / (z * z) + (3 / 64 : Rat) * (1 / z)) * z ^ 5 <
      ((3 * (545 / 634 : Rat) ^ 5 - 1) / 8) * z ^ 5 := by
    have hdiff := rat_mul_pos hgap hz5_pos
    grind
  have hpow5_exp : ((545 / 634 : Rat) * z) ^ 5 = (545 / 634 : Rat) ^ 5 * z ^ 5 := by grind
  grind

end SphericalWedgesAllD
