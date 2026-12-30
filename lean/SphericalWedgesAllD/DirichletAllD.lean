import SphericalWedgesAllD.Basic

/-!
All-dimension uniform Dirichlet angular counting bound via midpoint-convexity
induction over `Rat`:
- `H_D_base a y`: 3D base (`d = 3`, `p = 2`), proving `(H_D_base a y : Rat) <= (a / 2) * y^2`.
- `H_D_dim k a y`: recursive angular count in dimension `d = k + 3` (`p = k + 2`).
- `shifted_pow_pair` & `bottom_cell_pow_le`: midpoint convexity on shifted unit cells and
  truncated bottom cell.
- `dirichlet_angular_bound_all_d`: for EVERY `k : Nat` (`d = k + 3 >= 3`), EVERY `a > 0`,
  and EVERY `y >= 0`, `(H_D_dim k a y : Rat) <= a * y ^ (k + 2) / (fact (k + 2))`.
- `dirichlet_midpoint_sum_le`: quarter-step FLPS midpoint assembly.
-/
namespace SphericalWedgesAllD
open Lean.Grind

def H_D_base (a y : Rat) : Nat :=
  if y < 1 / 2 then 0
  else
    let L := y - 1 / 2
    let p := (ratFloor L).toNat
    sumToNat (fun n => (ratFloor (a * (L - (n : Rat)))).toNat) (p + 1)

def H_D_dim : Nat → Rat → Rat → Nat
  | 0, a, y => H_D_base a y
  | k + 1, a, y =>
    if y < 1 / 2 then 0
    else
      let m := (ratFloor (y - 1 / 2)).toNat
      sumToNat (fun j => H_D_dim k a (y - 1 / 2 - (j : Rat))) (m + 1)

theorem sumToRat_nat_id (m : Nat) :
    sumToRat (fun n => (n : Rat)) (m + 1) = (m : Rat) * ((m : Rat) + 1) / 2 := by
  induction m with
  | zero => simp [sumToRat]; grind
  | succ m ih =>
    simp only [sumToRat] at ih ⊢
    rw [ih]
    push_cast
    grind

theorem sum_linear_wedge (L : Rat) (p : Nat) :
    sumToRat (fun n => L - (n : Rat)) (p + 1) =
      ((p : Rat) + 1) * ((p : Rat) + 2 * (L - (p : Rat))) / 2 := by
  rw [sumToRat_sub]
  have hc : sumToRat (fun _ => L) (p + 1) = ((p : Rat) + 1) * L := by
    induction p with
    | zero => simp [sumToRat]; grind
    | succ p ih =>
      simp only [sumToRat] at ih ⊢
      rw [ih]
      push_cast
      grind
  rw [hc, sumToRat_nat_id]
  grind

theorem wedge_square_identity (p t : Rat) :
    (p + 1) * (p + 2 * t) =
      (p + t + 1 / 2) * (p + t + 1 / 2) - (t - 1 / 2) * (t - 1 / 2) := by
  grind

theorem dirichlet_base_bound (a y : Rat) (ha : 0 < a) (_hy : 0 ≤ y) :
    (H_D_base a y : Rat) ≤ a * (y ^ 2) / 2 := by
  by_cases hlt : y < 1 / 2
  · have hHD0 : H_D_base a y = 0 := by simp [H_D_base, hlt]
    rw [hHD0]
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0]
    exact rat_div_nonneg (mul_nonneg (by grind) (pow_nonneg (by grind) 2)) (by grind)
  · have hge : 1 / 2 ≤ y := by grind
    let L : Rat := y - 1 / 2
    have hL : 0 ≤ L := by grind
    have hfl_nn : 0 ≤ ratFloor L := ratFloor_nonneg hL
    let p : Nat := (ratFloor L).toNat
    have hp_cast : (p : Rat) = (ratFloor L : Rat) := toNat_cast_of_nonneg hfl_nn
    have hHD : H_D_base a y = sumToNat (fun n => (ratFloor (a * (L - (n : Rat)))).toNat) (p + 1) := by
      dsimp [H_D_base]
      have hnot : ¬(y < 1 / 2) := hlt
      simp [hnot, L, p]
    rw [hHD, sumToNat_cast]
    have hterm : ∀ n, n < p + 1 →
        ((ratFloor (a * (L - (n : Rat)))).toNat : Rat) ≤ a * (L - (n : Rat)) := by
      intro n hn
      have hnp : (n : Rat) ≤ (p : Rat) := by
        have : n ≤ p := by omega
        exact_mod_cast this
      have hLn : 0 ≤ L - (n : Rat) := by
        have hflL := ratFloor_le L
        grind
      have haLn : 0 ≤ a * (L - (n : Rat)) := mul_nonneg (by grind) hLn
      have hfl_a : 0 ≤ ratFloor (a * (L - (n : Rat))) := ratFloor_nonneg haLn
      rw [toNat_cast_of_nonneg hfl_a]
      exact ratFloor_le _
    have hsum_le : sumToRat (fun n => ((ratFloor (a * (L - (n : Rat)))).toNat : Rat)) (p + 1) ≤
        sumToRat (fun n => a * (L - (n : Rat))) (p + 1) := sumToRat_le (p + 1) hterm
    rw [sumToRat_scale, sum_linear_wedge] at hsum_le
    let t : Rat := L - (p : Rat)
    have hsq := wedge_square_identity (p : Rat) t
    have hy_eq : y = (p : Rat) + t + 1 / 2 := by grind
    have hsq_nn : 0 ≤ (t - 1 / 2) * (t - 1 / 2) := sq_nonneg _
    have hsub : ((p : Rat) + 1) * ((p : Rat) + 2 * t) ≤ y * y := by
      rw [hsq, ← hy_eq]
      grind
    have hmul := mul_nonneg (by grind : 0 ≤ a / 2) (by grind : 0 ≤ y * y - ((p : Rat) + 1) * ((p : Rat) + 2 * t))
    have hy2 : y ^ 2 = y * y := by grind
    rw [hy2]
    grind

theorem shifted_pow_pair (p : Nat) (m : Rat) (hm : 0 ≤ m) :
    2 * m ^ (p + 1) ≤ (m + 1 / 2) ^ (p + 1) + (m - 1 / 2) ^ (p + 1) ∧
    ((p + 1 : Nat) : Rat) * m ^ p ≤ (m + 1 / 2) ^ (p + 1) - (m - 1 / 2) ^ (p + 1) := by
  induction p with
  | zero =>
    simp [Rat.pow_zero, Rat.pow_succ]
    grind
  | succ p ih =>
    obtain ⟨ihS, ihD⟩ := ih
    let S := (m + 1 / 2) ^ (p + 1) + (m - 1 / 2) ^ (p + 1)
    let D := (m + 1 / 2) ^ (p + 1) - (m - 1 / 2) ^ (p + 1)
    have hS_id : (m + 1 / 2) ^ (p + 2) + (m - 1 / 2) ^ (p + 2) = m * S + (1 / 2 : Rat) * D := by
      rw [Rat.pow_succ, Rat.pow_succ]
      dsimp [S, D]
      grind
    have hD_id : (m + 1 / 2) ^ (p + 2) - (m - 1 / 2) ^ (p + 2) = m * D + (1 / 2 : Rat) * S := by
      rw [Rat.pow_succ, Rat.pow_succ]
      dsimp [S, D]
      grind
    have hmp_nn : 0 ≤ m ^ p := pow_nonneg hm p
    have hD_nn : 0 ≤ D := by
      have hp1 : (0 : Rat) ≤ ((p + 1 : Nat) : Rat) := by exact_mod_cast Nat.zero_le (p + 1)
      have := mul_nonneg hp1 hmp_nn
      dsimp [D]
      grind
    have hmS : 2 * m ^ (p + 2) ≤ m * S := by
      have h1 := mul_le_mul_of_nonneg_left ihS hm
      rw [Rat.pow_succ]
      dsimp [S] at h1 ⊢
      grind
    have hmD : ((p + 1 : Nat) : Rat) * m ^ (p + 1) ≤ m * D := by
      have h1 := mul_le_mul_of_nonneg_left ihD hm
      rw [Rat.pow_succ]
      dsimp [D] at h1 ⊢
      grind
    have hhalfD : 0 ≤ (1 / 2 : Rat) * D := mul_nonneg (by grind) hD_nn
    have hhalfS : m ^ (p + 1) ≤ (1 / 2 : Rat) * S := by
      dsimp [S]
      grind
    constructor
    · rw [hS_id]
      grind
    · rw [hD_id]
      have hcast : ((p + 2 : Nat) : Rat) = ((p + 1 : Nat) : Rat) + 1 := by
        push_cast
        grind
      rw [hcast]
      grind

private theorem nat_add_four_le_two_pow (k : Nat) : ((k + 4 : Nat) : Rat) ≤ (2 : Rat) ^ (k + 2) := by
  induction k with
  | zero =>
    decide
  | succ k ih =>
    have hstep : ((k + 5 : Nat) : Rat) ≤ 2 * ((k + 4 : Nat) : Rat) := by
      push_cast
      grind
    rw [Rat.pow_succ]
    grind

theorem bottom_cell_pow_le (p : Nat) (hp : 3 ≤ p) (t : Rat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (p : Rat) * t ^ (p - 1) ≤ (t + 1 / 2) ^ p := by
  rcases Nat.eq_or_lt_of_le hp with rfl | hgt
  · have hdiff : (t + 1 / 2) ^ 3 - (3 : Rat) * t ^ 2 =
        t ^ 3 + (3 / 2 : Rat) * t * (1 / 2 - t) + 1 / 8 := by grind
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
    have hmid : 0 ≤ (3 / 2 : Rat) * t * (1 / 2 - t) :=
      mul_nonneg (mul_nonneg (by grind) ht0) (by grind)
    grind
  · obtain ⟨k, rfl⟩ : ∃ k, p = k + 4 := ⟨p - 4, by omega⟩
    have hbase : 2 * t ≤ t + 1 / 2 := by grind
    have hpow : (2 * t) ^ (k + 3) ≤ (t + 1 / 2) ^ (k + 3) :=
      pow_le_pow_left (by grind) hbase (k + 3)
    have h2t : (2 * t) ^ (k + 3) = (2 : Rat) ^ (k + 3) * t ^ (k + 3) := by
      clear hpow hbase
      induction (k + 3) with
      | zero => simp [Rat.pow_zero]
      | succ n ih =>
        rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]
        grind
    have hhalf : (1 / 2 : Rat) * (t + 1 / 2) ^ (k + 3) ≤ (t + 1 / 2) ^ (k + 4) := by
      have hnn : 0 ≤ (t + 1 / 2) ^ (k + 3) := pow_nonneg (by grind) (k + 3)
      rw [Rat.pow_succ (t + 1 / 2) (k + 3), Rat.mul_comm ((t + 1 / 2) ^ (k + 3)) (t + 1 / 2)]
      exact mul_le_mul_of_nonneg_right (by grind : (1 / 2 : Rat) ≤ t + 1 / 2) hnn
    have hhalf2 : (1 / 2 : Rat) * (2 * t) ^ (k + 3) ≤ (1 / 2 : Rat) * (t + 1 / 2) ^ (k + 3) :=
      mul_le_mul_of_nonneg_left hpow (by grind)
    have h2pow : (2 : Rat) ^ (k + 2) * t ^ (k + 3) = (1 / 2 : Rat) * (2 * t) ^ (k + 3) := by
      rw [h2t, Rat.pow_succ]
      grind
    have hcoeff := nat_add_four_le_two_pow k
    have htnn : 0 ≤ t ^ (k + 3) := pow_nonneg ht0 (k + 3)
    have hcoeff_mul : ((k + 4 : Nat) : Rat) * t ^ (k + 3) ≤ (2 : Rat) ^ (k + 2) * t ^ (k + 3) :=
      mul_le_mul_of_nonneg_right hcoeff htnn
    have hsub : k + 4 - 1 = k + 3 := by omega
    rw [hsub]
    exact Rat.le_trans hcoeff_mul (Rat.le_trans (by rw [h2pow]; exact hhalf2) hhalf)

def posPart (x : Rat) : Rat := if x ≤ 0 then 0 else x

theorem posPart_nonneg (x : Rat) : 0 ≤ posPart x := by
  dsimp [posPart]
  split <;> grind

theorem posPart_eq_self {x : Rat} (hx : 0 ≤ x) : posPart x = x := by
  dsimp [posPart]
  split <;> grind

theorem posPart_eq_zero {x : Rat} (hx : x ≤ 0) : posPart x = 0 := by
  dsimp [posPart]
  split <;> grind

theorem midpoint_cell_pow_le (p : Nat) (hp : 3 ≤ p) (u : Rat) (hu : 1 / 2 ≤ u) :
    (p : Rat) * (u - 1 / 2) ^ (p - 1) ≤ (posPart u) ^ p - (posPart (u - 1)) ^ p := by
  rw [posPart_eq_self (by grind : 0 ≤ u)]
  by_cases hu1 : 1 ≤ u
  · rw [posPart_eq_self (by grind : 0 ≤ u - 1)]
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    subst hq
    have hm : 0 ≤ u - 1 / 2 := by grind
    have hpair := (shifted_pow_pair q (u - 1 / 2) hm).2
    have hadd : (u - 1 / 2) + 1 / 2 = u := by grind
    have hsub : (u - 1 / 2) - 1 / 2 = u - 1 := by grind
    rw [hadd, hsub] at hpair
    simpa using hpair
  · rw [posPart_eq_zero (by grind : u - 1 ≤ 0)]
    have hp0 : (0 : Rat) ^ p = 0 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Rat.pow_succ]
      grind
    rw [hp0]
    have hbot := bottom_cell_pow_le p hp (u - 1 / 2) (by grind) (by grind)
    have hadd : (u - 1 / 2) + 1 / 2 = u := by grind
    rw [hadd] at hbot
    grind

theorem sum_shifted_pow_le (p : Nat) (hp : 3 ≤ p) (y : Rat) (hy : 1 / 2 ≤ y) :
    sumToRat (fun j => (y - 1 / 2 - (j : Rat)) ^ (p - 1)) ((ratFloor (y - 1 / 2)).toNat + 1) ≤
      (y ^ p) / (p : Rat) := by
  let m : Nat := (ratFloor (y - 1 / 2)).toNat
  have hm_nn : 0 ≤ ratFloor (y - 1 / 2) := ratFloor_nonneg (by grind)
  have hm_cast : (m : Rat) = (ratFloor (y - 1 / 2) : Rat) := toNat_cast_of_nonneg hm_nn
  have hp_pos : (0 : Rat) < (p : Rat) := by exact_mod_cast (by omega : 0 < p)
  have hcell : ∀ j, j < m + 1 →
      (p : Rat) * (y - 1 / 2 - (j : Rat)) ^ (p - 1) ≤
        (posPart (y - (j : Rat))) ^ p - (posPart (y - ((j + 1 : Nat) : Rat))) ^ p := by
    intro j hj
    have hj_le : (j : Rat) ≤ (m : Rat) := by
      have : j ≤ m := by omega
      exact_mod_cast this
    have hfl := ratFloor_le (y - 1 / 2)
    have hu : 1 / 2 ≤ y - (j : Rat) := by grind
    have hmid := midpoint_cell_pow_le p hp (y - (j : Rat)) hu
    have h1 : y - (j : Rat) - 1 / 2 = y - 1 / 2 - (j : Rat) := by grind
    have h2 : y - (j : Rat) - 1 = y - ((j + 1 : Nat) : Rat) := by
      push_cast
      grind
    rw [h1, h2] at hmid
    exact hmid
  have hsum := sumToRat_le (m + 1) hcell
  rw [sumToRat_scale, sumToRat_telescope_rev (fun j => (posPart (y - (j : Rat))) ^ p)] at hsum
  have h0 : posPart (y - ((0 : Nat) : Rat)) = y := by
    have hsub0 : y - ((0 : Nat) : Rat) = y := by push_cast; grind
    rw [hsub0, posPart_eq_self (by grind)]
  have htail_nn : 0 ≤ (posPart (y - ((m + 1 : Nat) : Rat))) ^ p :=
    pow_nonneg (posPart_nonneg _) p
  rw [h0] at hsum
  have hle : (p : Rat) * sumToRat (fun j => (y - 1 / 2 - (j : Rat)) ^ (p - 1)) (m + 1) ≤ y ^ p := by
    grind
  have hdiv := rat_div_le_div_of_le hp_pos hle
  have hp_ne : (p : Rat) ≠ 0 := by grind
  have hsimp : (p : Rat) * sumToRat (fun j => (y - 1 / 2 - (j : Rat)) ^ (p - 1)) (m + 1) / (p : Rat) =
      sumToRat (fun j => (y - 1 / 2 - (j : Rat)) ^ (p - 1)) (m + 1) := by
    rw [Rat.div_def]
    have hinv : (p : Rat) * (p : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (p : Rat) hp_ne
    grind
  rw [hsimp] at hdiv
  exact hdiv

theorem dirichlet_angular_bound_all_d (k : Nat) (a y : Rat) (ha : 0 < a) (hy : 0 ≤ y) :
    (H_D_dim k a y : Rat) ≤ a * (y ^ (k + 2)) / ((fact (k + 2) : Nat) : Rat) := by
  induction k generalizing y with
  | zero =>
    have hfact : ((fact 2 : Nat) : Rat) = 2 := by decide
    rw [hfact]
    exact dirichlet_base_bound a y ha hy
  | succ k ih =>
    by_cases hlt : y < 1 / 2
    · have h0 : H_D_dim (k + 1) a y = 0 := by simp [H_D_dim, hlt]
      rw [h0]
      have hz : ((0 : Nat) : Rat) = 0 := rfl
      rw [hz]
      have hfpos : (0 : Rat) < ((fact (k + 3) : Nat) : Rat) := by
        exact_mod_cast fact_pos (k + 3)
      exact rat_div_nonneg (mul_nonneg (by grind) (pow_nonneg hy (k + 3))) hfpos
    · have hyge : 1 / 2 ≤ y := by grind
      let m : Nat := (ratFloor (y - 1 / 2)).toNat
      have hm_nn : 0 ≤ ratFloor (y - 1 / 2) := ratFloor_nonneg (by grind)
      have hm_cast : (m : Rat) = (ratFloor (y - 1 / 2) : Rat) := toNat_cast_of_nonneg hm_nn
      have hrec : H_D_dim (k + 1) a y =
          sumToNat (fun j => H_D_dim k a (y - 1 / 2 - (j : Rat))) (m + 1) := by
        dsimp [H_D_dim]
        have hnot : ¬(y < 1 / 2) := hlt
        simp [hnot, m]
      rw [hrec, sumToNat_cast]
      have hterm : ∀ j, j < m + 1 →
          (H_D_dim k a (y - 1 / 2 - (j : Rat)) : Rat) ≤
            (a / ((fact (k + 2) : Nat) : Rat)) *
              (y - 1 / 2 - (j : Rat)) ^ (k + 2) := by
        intro j hj
        have hj_le : (j : Rat) ≤ (m : Rat) := by
          have : j ≤ m := by omega
          exact_mod_cast this
        have hfl := ratFloor_le (y - 1 / 2)
        have harg : 0 ≤ y - 1 / 2 - (j : Rat) := by grind
        have hih := ih (y - 1 / 2 - (j : Rat)) harg
        rw [Rat.div_def, Rat.div_def] at hih ⊢
        grind
      have hsum_le := sumToRat_le (m + 1) hterm
      rw [sumToRat_scale] at hsum_le
      have hpow_le := sum_shifted_pow_le (k + 3) (by omega) y hyge
      have hsub : k + 3 - 1 = k + 2 := by omega
      rw [hsub] at hpow_le
      have hf2_pos : (0 : Rat) < ((fact (k + 2) : Nat) : Rat) := by
        exact_mod_cast fact_pos (k + 2)
      have hc_nn : 0 ≤ a / ((fact (k + 2) : Nat) : Rat) :=
        rat_div_nonneg (by grind) hf2_pos
      have hmul := mul_le_mul_of_nonneg_left hpow_le hc_nn
      have hprod : (a / ((fact (k + 2) : Nat) : Rat)) * ((y ^ (k + 3)) / ((k + 3 : Nat) : Rat)) =
          a * (y ^ (k + 3)) / ((fact (k + 3) : Nat) : Rat) := by
        have hfact : ((fact (k + 3) : Nat) : Rat) =
            ((k + 3 : Nat) : Rat) * ((fact (k + 2) : Nat) : Rat) := by
          rw [fact_succ]
          push_cast
          grind
        rw [hfact]
        have hf2_ne : ((fact (k + 2) : Nat) : Rat) ≠ 0 := by grind
        have hk3_pos : (0 : Rat) < ((k + 3 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos (k + 2)
        have hk3_ne : ((k + 3 : Nat) : Rat) ≠ 0 := by grind
        rw [Rat.div_def, Rat.div_def, Rat.div_def]
        have hinv1 := Rat.mul_inv_cancel ((fact (k + 2) : Nat) : Rat) hf2_ne
        have hinv2 := Rat.mul_inv_cancel ((k + 3 : Nat) : Rat) hk3_ne
        have hinv3 := Rat.mul_inv_cancel (((k + 3 : Nat) : Rat) * ((fact (k + 2) : Nat) : Rat))
          (by have := rat_mul_pos hk3_pos hf2_pos; grind)
        have hinv_eq : (((k + 3 : Nat) : Rat) * ((fact (k + 2) : Nat) : Rat))⁻¹ =
            ((k + 3 : Nat) : Rat)⁻¹ * ((fact (k + 2) : Nat) : Rat)⁻¹ := by
          grind
        rw [hinv_eq]
        grind
      grind

theorem dirichlet_midpoint_sum_le (k : Nat) (a I : Rat) (F cellInt : Nat → Rat) (M : Nat)
    (ha : 0 < a)
    (hmid : ∀ j, j < M → F j ≤ cellInt j)
    (hint : sumToRat cellInt M ≤ I) :
    (a / ((fact (k + 2) : Nat) : Rat)) * sumToRat F M ≤
      (a / ((fact (k + 2) : Nat) : Rat)) * I := by
  have hsum : sumToRat F M ≤ sumToRat cellInt M := sumToRat_le M hmid
  have hfpos : (0 : Rat) < ((fact (k + 2) : Nat) : Rat) := by
    exact_mod_cast fact_pos (k + 2)
  have hc_nn : 0 ≤ a / ((fact (k + 2) : Nat) : Rat) :=
    rat_div_nonneg (by grind) hfpos
  exact mul_le_mul_of_nonneg_left (by grind) hc_nn

end SphericalWedgesAllD
