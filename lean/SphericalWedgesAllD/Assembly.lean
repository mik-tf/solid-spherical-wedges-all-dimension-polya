import SphericalWedgesAllD.Basic
import SphericalWedgesAllD.DirichletAllD
import SphericalWedgesAllD.NeumannProduct
import SphericalWedgesAllD.SmallZ
import SphericalWedgesAllD.LargeZ

/-!
Master assembly theorems for `SphericalWedgesAllD`:
1. `layer_cake_sum`: finite layer-cake double-sum swap.
2. `robin_strict_comparison`: abstract conditional strict Robin comparison.
3. `dirichlet_all_d_master`: all-dimension (`d = k + 3 >= 3`) Dirichlet assembly.
4. `neumann_small_z_master_d456`: small-frequency (`0 < z <= 7`) master checks for `d = 4, 5, 6`.
5. `neumann_large_z_master_d456`: large-frequency (`z >= 16`) trapezoid minus deficit assembly
   for `d = 4, 5, 6`.
-/
namespace SphericalWedgesAllD
open Lean.Grind

theorem layer_cake_sum (ind : Nat → Nat → Nat) (A B : Nat) :
    sumToNat (fun i => sumToNat (fun j => ind i j) B) A =
    sumToNat (fun j => sumToNat (fun i => ind i j) A) B := by
  induction A with
  | zero =>
    simp only [sumToNat]
    induction B with
    | zero => rfl
    | succ B ihB =>
      simp only [sumToNat]
      omega
  | succ A ihA =>
    simp only [sumToNat]
    rw [ihA]
    have hadd := sumToNat_add (fun j => sumToNat (fun i => ind i j) A) (fun j => ind A j) B
    rw [← hadd]

theorem robin_strict_comparison (QN QR boundaryTerm muN muR : Rat)
    (hb : 0 ≤ boundaryTerm) (hdiff : QN = QR - boundaryTerm)
    (hN : muN ≤ QN) (hR : QR ≤ muR)
    (hstrict : QR = muR → 0 < boundaryTerm) :
    muN < muR := by
  by_cases hqr : QR = muR
  · have hpos := hstrict hqr
    grind
  · grind

theorem dirichlet_all_d_master (k : Nat) (a I : Rat) (X F cellInt : Nat → Rat) (M : Nat)
    (ha : 0 < a)
    (hX : ∀ j, j < M → 0 ≤ X j)
    (hFX : ∀ j, j < M → F j = X j ^ (k + 2))
    (hmid : ∀ j, j < M → F j ≤ cellInt j)
    (hint : sumToRat cellInt M ≤ I) :
    sumToRat (fun j => (H_D_dim k a (X j) : Rat)) M ≤
      (a / ((fact (k + 2) : Nat) : Rat)) * I := by
  have h1 : sumToRat (fun j => (H_D_dim k a (X j) : Rat)) M ≤
      sumToRat (fun j => (a / ((fact (k + 2) : Nat) : Rat)) * F j) M := by
    apply sumToRat_le M
    intro j hj
    rw [hFX j hj]
    have hb := dirichlet_angular_bound_all_d k a (X j) ha (hX j hj)
    rw [Rat.div_def] at hb ⊢
    grind
  rw [sumToRat_scale] at h1
  have h2 := dirichlet_midpoint_sum_le k a I F cellInt M ha hmid hint
  exact Rat.le_trans h1 h2

theorem neumann_small_z_master_d4 (a z L : Rat) (ha : 0 < a) (hz : 0 < z) (_hz7 : z ≤ 7)
    (hL0 : 0 < L) (hLz : L * (2 * L + 4) = z * z)
    (hL_mono : P_prod 3 (41 / 10) ^ 2 / ((41 / 10 : Rat) * (2 * (41 / 10) + 4)) ^ 4 ≤
      P_prod 3 L ^ 2 / (L * (2 * L + 4)) ^ 4) :
    a * P_prod 3 L / 6 ≤ (H_N_dim 1 a (L + 1) : Rat) ∧
    (3 / 64 : Rat) ^ 2 < P_prod 3 L ^ 2 / (z ^ 4) ^ 2 := by
  have h1 := neumann_product_bound_all_d 1 a (L + 1) ha (by grind)
  have hfact : ((fact 3 : Nat) : Rat) = 6 := by decide
  rw [hfact] at h1
  have heq : L + 1 - ((1 + 1 : Nat) : Rat) / 2 = L := by push_cast; grind
  rw [heq] at h1
  exact ⟨h1, neumann_small_z_bound_d4 z L hz hL0 hLz hL_mono⟩

theorem neumann_small_z_master_d5 (a pi z L : Rat) (ha : 0 < a) (hpi : 3 < pi)
    (hz : 0 < z) (_hz7 : z ≤ 7) (hL0 : 0 < L) (hLz : L * (2 * L + 5) = z * z)
    (hL_mono : P_prod 4 (39 / 10) ^ 2 / ((39 / 10 : Rat) * (2 * (39 / 10) + 5)) ^ 5 ≤
      P_prod 4 L ^ 2 / (L * (2 * L + 5)) ^ 5) :
    a * P_prod 4 L / 24 ≤ (H_N_dim 2 a (L + 3 / 2) : Rat) ∧
    (8 / (75 * pi)) ^ 2 < P_prod 4 L ^ 2 / (z ^ 5) ^ 2 := by
  have h1 := neumann_product_bound_all_d 2 a (L + 3 / 2) ha (by grind)
  have hfact : ((fact 4 : Nat) : Rat) = 24 := by decide
  rw [hfact] at h1
  have heq : L + 3 / 2 - ((2 + 1 : Nat) : Rat) / 2 = L := by push_cast; grind
  rw [heq] at h1
  exact ⟨h1, neumann_small_z_bound_d5 pi z L hpi hz hL0 hLz hL_mono⟩

theorem neumann_small_z_master_d6 (a z L : Rat) (ha : 0 < a) (hz : 0 < z) (_hz7 : z ≤ 7)
    (hL0 : 0 < L) (hLz : L * (2 * L + 6) = z * z)
    (hL_mono : P_prod 5 (37 / 10) ^ 2 / ((37 / 10 : Rat) * (2 * (37 / 10) + 6)) ^ 6 ≤
      P_prod 5 L ^ 2 / (L * (2 * L + 6)) ^ 6) :
    a * P_prod 5 L / 120 ≤ (H_N_dim 3 a (L + 2) : Rat) ∧
    (5 / 192 : Rat) ^ 2 < P_prod 5 L ^ 2 / (z ^ 6) ^ 2 := by
  have h1 := neumann_product_bound_all_d 3 a (L + 2) ha (by grind)
  have hfact : ((fact 5 : Nat) : Rat) = 120 := by decide
  rw [hfact] at h1
  have heq : L + 2 - ((3 + 1 : Nat) : Rat) / 2 = L := by push_cast; grind
  rw [heq] at h1
  exact ⟨h1, neumann_small_z_bound_d6 z L hz hL0 hLz hL_mono⟩

theorem neumann_large_z_master_d4 (a z pi c z23 I3 int0 : Rat)
    (X F3 F1 cellInt tailInt : Nat → Rat) (M : Nat)
    (ha : 0 < a) (hM : 0 < M) (hz : 16 ≤ z) (hpi22 : pi < 22 / 7) (hpi0 : 0 < pi)
    (hc0 : 0 ≤ c) (hc3 : c * c * c = 9 * pi * pi / 128)
    (hz23_0 : 0 ≤ z23) (hz23_3 : z23 * z23 * z23 = z * z)
    (hX0_lb : z * (1 - c / z23) ≤ X 0)
    (hX_nn : ∀ j, j < M → 0 ≤ X j)
    (hX0_le : X 0 ≤ z)
    (hF3 : ∀ j, j ≤ M → F3 j = X j ^ 3)
    (hF1 : ∀ j, j < M → F1 j = X j)
    (hFM : F3 M = 0)
    (h0 : int0 ≤ (z ^ 3 + F3 0) / 8)
    (hcell : ∀ j, j < M → cellInt j ≤ (F3 j + F3 (j + 1)) / 2)
    (hI3 : I3 = int0 + sumToRat cellInt M)
    (hmono1 : ∀ j, j < M - 1 → F1 (j + 1) ≤ tailInt j)
    (htail1 : sumToRat tailInt (M - 1) ≤ (1 / 8 : Rat) * z ^ 2) :
    (a / 6) * I3 < sumToRat (fun j => (H_N_dim 1 a (X j) : Rat)) M := by
  have hHN : sumToRat (fun j => (a / 6) * (F3 j - C_p 3 * F1 j)) M ≤
      sumToRat (fun j => (H_N_dim 1 a (X j) : Rat)) M := by
    apply sumToRat_le M
    intro j hj
    have hb := neumann_sharp_y_bound_d4 a (X j) ha (hX_nn j hj)
    rw [hF3 j (by omega), hF1 j hj]
    rw [Rat.div_def] at hb ⊢
    grind
  have hsplit : sumToRat (fun j => (a / 6) * (F3 j - C_p 3 * F1 j)) M =
      (a / 6) * (sumToRat F3 M - C_p 3 * sumToRat F1 M) := by
    rw [sumToRat_scale, sumToRat_sub, sumToRat_scale]
  have htrap := neumann_trapezoid_sum_ge_all_d (z ^ 3) I3 int0 F3 cellInt M h0 hcell hFM hI3
  have hdef := neumann_sum_deficit_ub F1 tailInt z ((1 / 8 : Rat) * z ^ 2) M hM
    (by rw [hF1 0 hM]; exact hX0_le) hmono1 htail1
  have hsurp := neumann_large_z_surplus_d4 z pi c z23 (X 0) hz hpi22 hpi0 hc0 hc3 hz23_0 hz23_3 hX0_lb
  rw [← hF3 0 (by omega)] at hsurp
  have hCp_pos : (0 : Rat) ≤ C_p 3 := by dsimp [C_p]; grind
  have hdiff_pos : 0 < (sumToRat F3 M - C_p 3 * sumToRat F1 M) - I3 := by
    have hmul := mul_le_mul_of_nonneg_left hdef hCp_pos
    grind
  have ha6_pos : 0 < a / 6 := rat_div_pos ha (by grind)
  have hprod := rat_mul_pos ha6_pos hdiff_pos
  grind

theorem neumann_large_z_master_d5 (a z pi c z23 I4 int0 : Rat)
    (X F4 F2 cellInt tailInt : Nat → Rat) (M : Nat)
    (ha : 0 < a) (hM : 0 < M) (hz : 16 ≤ z) (hpi3 : 3 < pi) (hpi22 : pi < 22 / 7)
    (hc0 : 0 ≤ c) (hc3 : c * c * c = 9 * pi * pi / 128)
    (hz23_0 : 0 ≤ z23) (hz23_3 : z23 * z23 * z23 = z * z)
    (hX0_lb : z * (1 - c / z23) ≤ X 0)
    (hX_nn : ∀ j, j < M → 0 ≤ X j)
    (hX0_le : X 0 ≤ z)
    (hF4 : ∀ j, j ≤ M → F4 j = X j ^ 4)
    (hF2 : ∀ j, j < M → F2 j = X j ^ 2)
    (hFM : F4 M = 0)
    (h0 : int0 ≤ (z ^ 4 + F4 0) / 8)
    (hcell : ∀ j, j < M → cellInt j ≤ (F4 j + F4 (j + 1)) / 2)
    (hI4 : I4 = int0 + sumToRat cellInt M)
    (hmono2 : ∀ j, j < M - 1 → F2 (j + 1) ≤ tailInt j)
    (htail2 : sumToRat tailInt (M - 1) ≤ (2 / (9 * pi)) * z ^ 3) :
    (a / 24) * I4 < sumToRat (fun j => (H_N_dim 2 a (X j) : Rat)) M := by
  have hHN : sumToRat (fun j => (a / 24) * (F4 j - C_p 4 * F2 j)) M ≤
      sumToRat (fun j => (H_N_dim 2 a (X j) : Rat)) M := by
    apply sumToRat_le M
    intro j hj
    have hb := neumann_sharp_y_bound_d5 a (X j) ha (hX_nn j hj)
    rw [hF4 j (by omega), hF2 j hj]
    rw [Rat.div_def] at hb ⊢
    grind
  have hsplit : sumToRat (fun j => (a / 24) * (F4 j - C_p 4 * F2 j)) M =
      (a / 24) * (sumToRat F4 M - C_p 4 * sumToRat F2 M) := by
    rw [sumToRat_scale, sumToRat_sub, sumToRat_scale]
  have htrap := neumann_trapezoid_sum_ge_all_d (z ^ 4) I4 int0 F4 cellInt M h0 hcell hFM hI4
  have hF2_0 : F2 0 ≤ z ^ 2 := by
    rw [hF2 0 hM]
    exact pow_le_pow_left (hX_nn 0 hM) hX0_le 2
  have hdef := neumann_sum_deficit_ub F2 tailInt (z ^ 2) ((2 / (9 * pi)) * z ^ 3) M hM
    hF2_0 hmono2 htail2
  have hsurp := neumann_large_z_surplus_d5 z pi c z23 (X 0) hz hpi3 hpi22 hc0 hc3 hz23_0 hz23_3 hX0_lb
  rw [← hF4 0 (by omega)] at hsurp
  have hCp_pos : (0 : Rat) ≤ C_p 4 := by dsimp [C_p]; grind
  have hdiff_pos : 0 < (sumToRat F4 M - C_p 4 * sumToRat F2 M) - I4 := by
    have hmul := mul_le_mul_of_nonneg_left hdef hCp_pos
    grind
  have ha24_pos : 0 < a / 24 := rat_div_pos ha (by grind)
  have hprod := rat_mul_pos ha24_pos hdiff_pos
  grind

theorem neumann_large_z_master_d6 (a z pi c z23 I5 int0 : Rat)
    (X F5 F3 cellInt tailInt : Nat → Rat) (M : Nat)
    (ha : 0 < a) (hM : 0 < M) (hz : 16 ≤ z) (hpi22 : pi < 22 / 7) (hpi0 : 0 < pi)
    (hc0 : 0 ≤ c) (hc3 : c * c * c = 9 * pi * pi / 128)
    (hz23_0 : 0 ≤ z23) (hz23_3 : z23 * z23 * z23 = z * z)
    (hX0_lb : z * (1 - c / z23) ≤ X 0)
    (hX_nn : ∀ j, j < M → 0 ≤ X j)
    (hX0_le : X 0 ≤ z)
    (hF5 : ∀ j, j ≤ M → F5 j = X j ^ 5)
    (hF3 : ∀ j, j < M → F3 j = X j ^ 3)
    (hFM : F5 M = 0)
    (h0 : int0 ≤ (z ^ 5 + F5 0) / 8)
    (hcell : ∀ j, j < M → cellInt j ≤ (F5 j + F5 (j + 1)) / 2)
    (hI5 : I5 = int0 + sumToRat cellInt M)
    (hmono3 : ∀ j, j < M - 1 → F3 (j + 1) ≤ tailInt j)
    (htail3 : sumToRat tailInt (M - 1) ≤ (3 / 64 : Rat) * z ^ 4) :
    (a / 120) * I5 < sumToRat (fun j => (H_N_dim 3 a (X j) : Rat)) M := by
  have hHN : sumToRat (fun j => (a / 120) * (F5 j - C_p 5 * F3 j)) M ≤
      sumToRat (fun j => (H_N_dim 3 a (X j) : Rat)) M := by
    apply sumToRat_le M
    intro j hj
    have hb := neumann_sharp_y_bound_d6 a (X j) ha (hX_nn j hj)
    rw [hF5 j (by omega), hF3 j hj]
    rw [Rat.div_def] at hb ⊢
    grind
  have hsplit : sumToRat (fun j => (a / 120) * (F5 j - C_p 5 * F3 j)) M =
      (a / 120) * (sumToRat F5 M - C_p 5 * sumToRat F3 M) := by
    rw [sumToRat_scale, sumToRat_sub, sumToRat_scale]
  have htrap := neumann_trapezoid_sum_ge_all_d (z ^ 5) I5 int0 F5 cellInt M h0 hcell hFM hI5
  have hF3_0 : F3 0 ≤ z ^ 3 := by
    rw [hF3 0 hM]
    exact pow_le_pow_left (hX_nn 0 hM) hX0_le 3
  have hdef := neumann_sum_deficit_ub F3 tailInt (z ^ 3) ((3 / 64 : Rat) * z ^ 4) M hM
    hF3_0 hmono3 htail3
  have hsurp := neumann_large_z_surplus_d6 z pi c z23 (X 0) hz hpi22 hpi0 hc0 hc3 hz23_0 hz23_3 hX0_lb
  rw [← hF5 0 (by omega)] at hsurp
  have hCp_pos : (0 : Rat) ≤ C_p 5 := by dsimp [C_p]; grind
  have hdiff_pos : 0 < (sumToRat F5 M - C_p 5 * sumToRat F3 M) - I5 := by
    have hmul := mul_le_mul_of_nonneg_left hdef hCp_pos
    grind
  have ha120_pos : 0 < a / 120 := rat_div_pos ha (by grind)
  have hprod := rat_mul_pos ha120_pos hdiff_pos
  grind

end SphericalWedgesAllD
