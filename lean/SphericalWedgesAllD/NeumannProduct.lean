import SphericalWedgesAllD.Basic
import SphericalWedgesAllD.DirichletAllD

/-!
Higher-dimensional uniform Neumann angular product bounds over `Rat`:
- `H_N_base a y`: 3D base (`d = 3`, `p = 2`), proving `(a / 2) * (y^2 - 1/4) <= (H_N_base a y : Rat)`.
- `H_N_dim k a y`: recursive angular count in dimension `d = k + 3` (`p = k + 2`).
- `P_prod p L`: rising product `prod_{i=0}^{p-1} (L + i)` with telescoping identity
  `P_prod (p + 1) x - P_prod (p + 1) (x - 1) = (p + 1) * P_prod p x`.
- `neumann_product_bound_all_d`: for EVERY `k : Nat` (`d = k + 3 >= 3`), EVERY `a > 0`,
  and EVERY `y >= (k + 1) / 2`,
  `a * P_prod (k + 2) (y - (k + 1) / 2) / (fact (k + 2)) <= (H_N_dim k a y : Rat)`.
- `C_p p = p * (p^2 - 1) / 24` and explicit sharp bounds `y^p - C_p p * y^(p - 2)`
  for `d = 3, 4, 5, 6` (`p = 2, 3, 4, 5`) across ALL `y >= 0`.
-/
namespace SphericalWedgesAllD
open Lean.Grind

def H_N_base (a y : Rat) : Nat :=
  if y < 1 / 2 then 0
  else
    let L := y - 1 / 2
    let p := (ratFloor L).toNat
    H_D_base a y + p + 1

def H_N_dim : Nat → Rat → Rat → Nat
  | 0, a, y => H_N_base a y
  | k + 1, a, y =>
    if y < 1 / 2 then 0
    else
      let m := (ratFloor (y - 1 / 2)).toNat
      sumToNat (fun j => H_N_dim k a (y - 1 / 2 - (j : Rat))) (m + 1)

theorem t_minus_half_sq_le (t : Rat) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (t - 1 / 2) * (t - 1 / 2) ≤ 1 / 4 := by
  have hprod : 0 ≤ (1 / 2 - (t - 1 / 2)) * (1 / 2 + (t - 1 / 2)) :=
    mul_nonneg (by grind) (by grind)
  grind

theorem neumann_base_bound (a y : Rat) (ha : 0 < a) (_hy : 0 ≤ y) :
    (a / 2) * (y * y - 1 / 4) ≤ (H_N_base a y : Rat) := by
  by_cases hlt : y < 1 / 2
  · have hHN0 : H_N_base a y = 0 := by simp [H_N_base, hlt]
    rw [hHN0]
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0]
    have hprod : 0 ≤ (1 / 2 - y) * (1 / 2 + y) := mul_nonneg (by grind) (by grind)
    have hle : 0 ≤ (a / 2) * (1 / 4 - y * y) := mul_nonneg (by grind) (by grind)
    grind
  · have hge : 1 / 2 ≤ y := by grind
    let L : Rat := y - 1 / 2
    have hL : 0 ≤ L := by grind
    have hfl_nn : 0 ≤ ratFloor L := ratFloor_nonneg hL
    let p : Nat := (ratFloor L).toNat
    have hp_cast : (p : Rat) = (ratFloor L : Rat) := toNat_cast_of_nonneg hfl_nn
    have hHN : H_N_base a y =
        sumToNat (fun n => (ratFloor (a * (L - (n : Rat)))).toNat + 1) (p + 1) := by
      have h1 : H_N_base a y = H_D_base a y + p + 1 := by
        dsimp [H_N_base]
        have hnot : ¬(y < 1 / 2) := hlt
        simp [hnot, L, p]
      have h2 : H_D_base a y =
          sumToNat (fun n => (ratFloor (a * (L - (n : Rat)))).toNat) (p + 1) := by
        dsimp [H_D_base]
        have hnot : ¬(y < 1 / 2) := hlt
        simp [hnot, L, p]
      have h3 : ∀ m : Nat, sumToNat (fun _ => 1) m = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp only [sumToNat]; omega
      rw [h1, h2]
      have hsum := sumToNat_add (fun n => (ratFloor (a * (L - (n : Rat)))).toNat) (fun _ => 1) (p + 1)
      rw [hsum, h3 (p + 1)]
      omega
    rw [hHN, sumToNat_cast]
    have hterm : ∀ n, n < p + 1 →
        a * (L - (n : Rat)) ≤ (((ratFloor (a * (L - (n : Rat)))).toNat + 1 : Nat) : Rat) := by
      intro n hn
      have hnp : (n : Rat) ≤ (p : Rat) := by
        have : n ≤ p := by omega
        exact_mod_cast this
      have hLn : 0 ≤ L - (n : Rat) := by
        have hflL := ratFloor_le L
        grind
      have haLn : 0 ≤ a * (L - (n : Rat)) := mul_nonneg (by grind) hLn
      have hfl_a : 0 ≤ ratFloor (a * (L - (n : Rat))) := ratFloor_nonneg haLn
      push_cast
      rw [toNat_cast_of_nonneg hfl_a]
      have hlt1 := lt_ratFloor_add_one (a * (L - (n : Rat)))
      grind
    have hsum_ge : sumToRat (fun n => a * (L - (n : Rat))) (p + 1) ≤
        sumToRat (fun n => (((ratFloor (a * (L - (n : Rat)))).toNat + 1 : Nat) : Rat)) (p + 1) :=
      sumToRat_le (p + 1) hterm
    rw [sumToRat_scale, sum_linear_wedge] at hsum_ge
    let t : Rat := L - (p : Rat)
    have ht0 : 0 ≤ t := by
      have hflL := ratFloor_le L
      grind
    have ht1 : t < 1 := by
      have hltL := lt_ratFloor_add_one L
      grind
    have htsq := t_minus_half_sq_le t ht0 ht1
    have hsq := wedge_square_identity (p : Rat) t
    have hy_eq : y = (p : Rat) + t + 1 / 2 := by grind
    have hfinal : (a / 2) * (y * y - 1 / 4) ≤
        a * (((p : Rat) + 1) * ((p : Rat) + 2 * t) / 2) := by
      have hsub : y * y - 1 / 4 ≤ ((p : Rat) + 1) * ((p : Rat) + 2 * t) := by
        rw [hsq, ← hy_eq]
        grind
      have := mul_nonneg (by grind : 0 ≤ a / 2) (by grind : 0 ≤ ((p : Rat) + 1) * ((p : Rat) + 2 * t) - (y * y - 1 / 4))
      grind
    grind

def P_prod : Nat → Rat → Rat
  | 0, _ => 1
  | p + 1, x => P_prod p x * (x + (p : Rat))

theorem P_prod_nonneg (p : Nat) (x : Rat) (hx : 0 ≤ x) : 0 ≤ P_prod p x := by
  induction p with
  | zero => simp [P_prod]; grind
  | succ p ih =>
    dsimp [P_prod]
    have hp : (0 : Rat) ≤ (p : Rat) := by exact_mod_cast Nat.zero_le p
    exact mul_nonneg ih (by grind)

theorem P_prod_shift_left (p : Nat) (x : Rat) :
    P_prod (p + 1) (x - 1) = (x - 1) * P_prod p x := by
  induction p with
  | zero => simp [P_prod]; grind
  | succ p ih =>
    dsimp [P_prod] at ih ⊢
    rw [ih]
    have hcast : x - 1 + ((p + 1 : Nat) : Rat) = x + (p : Rat) := by
      push_cast
      grind
    rw [hcast]
    grind

theorem P_prod_diff (p : Nat) (x : Rat) :
    P_prod (p + 1) x - P_prod (p + 1) (x - 1) = ((p + 1 : Nat) : Rat) * P_prod p x := by
  rw [P_prod_shift_left]
  dsimp [P_prod]
  push_cast
  grind

theorem P_prod_neg_tail (p : Nat) (t : Rat) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    P_prod (p + 1) (t - 1) ≤ 0 := by
  rw [P_prod_shift_left]
  have hp_nn : 0 ≤ P_prod p t := P_prod_nonneg p t ht0
  have := mul_nonneg (by grind : 0 ≤ 1 - t) hp_nn
  grind

theorem sum_P_prod_ge (p : Nat) (L : Rat) (hL : 0 ≤ L) :
    P_prod (p + 1) L / ((p + 1 : Nat) : Rat) ≤
      sumToRat (fun j => P_prod p (L - (j : Rat))) ((ratFloor L).toNat + 1) := by
  let m : Nat := (ratFloor L).toNat
  have hm_nn : 0 ≤ ratFloor L := ratFloor_nonneg hL
  have hm_cast : (m : Rat) = (ratFloor L : Rat) := toNat_cast_of_nonneg hm_nn
  have hp_pos : (0 : Rat) < ((p + 1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos p
  have hcell : ∀ j, j < m + 1 →
      ((p + 1 : Nat) : Rat) * P_prod p (L - (j : Rat)) =
        P_prod (p + 1) (L - (j : Rat)) - P_prod (p + 1) (L - ((j + 1 : Nat) : Rat)) := by
    intro j _
    have heq : L - ((j + 1 : Nat) : Rat) = (L - (j : Rat)) - 1 := by
      push_cast
      grind
    rw [heq, P_prod_diff]
  have hsum : ((p + 1 : Nat) : Rat) * sumToRat (fun j => P_prod p (L - (j : Rat))) (m + 1) =
      P_prod (p + 1) L - P_prod (p + 1) (L - ((m + 1 : Nat) : Rat)) := by
    rw [← sumToRat_scale]
    have hcongr : sumToRat (fun j => ((p + 1 : Nat) : Rat) * P_prod p (L - (j : Rat))) (m + 1) =
        sumToRat (fun j => P_prod (p + 1) (L - (j : Rat)) - P_prod (p + 1) (L - ((j + 1 : Nat) : Rat))) (m + 1) :=
      sumToRat_congr (m + 1) hcell
    rw [hcongr, sumToRat_telescope_rev (fun j => P_prod (p + 1) (L - (j : Rat)))]
    have h0 : L - ((0 : Nat) : Rat) = L := by push_cast; grind
    rw [h0]
  have ht0 : 0 ≤ L - (m : Rat) := by
    have hfl := ratFloor_le L
    grind
  have ht1 : L - (m : Rat) < 1 := by
    have hlt := lt_ratFloor_add_one L
    grind
  have htail_le : P_prod (p + 1) (L - ((m + 1 : Nat) : Rat)) ≤ 0 := by
    have heq : L - ((m + 1 : Nat) : Rat) = (L - (m : Rat)) - 1 := by
      push_cast
      grind
    rw [heq]
    exact P_prod_neg_tail p (L - (m : Rat)) ht0 ht1
  have hle : P_prod (p + 1) L ≤ ((p + 1 : Nat) : Rat) * sumToRat (fun j => P_prod p (L - (j : Rat))) (m + 1) := by
    grind
  have hdiv := rat_div_le_div_of_le hp_pos hle
  have hp_ne : ((p + 1 : Nat) : Rat) ≠ 0 := by grind
  have hsimp : ((p + 1 : Nat) : Rat) * sumToRat (fun j => P_prod p (L - (j : Rat))) (m + 1) / ((p + 1 : Nat) : Rat) =
      sumToRat (fun j => P_prod p (L - (j : Rat))) (m + 1) := by
    rw [Rat.div_def]
    have hinv : ((p + 1 : Nat) : Rat) * ((p + 1 : Nat) : Rat)⁻¹ = 1 :=
      Rat.mul_inv_cancel ((p + 1 : Nat) : Rat) hp_ne
    grind
  rw [hsimp] at hdiv
  exact hdiv

private theorem floor_le_floor {x y : Rat} (hxy : x ≤ y) : ratFloor x ≤ ratFloor y := by
  have h1 : (ratFloor x : Rat) ≤ y := by
    have := ratFloor_le x
    grind
  have hlt : (ratFloor x : Rat) < (ratFloor y : Rat) + 1 := by
    have := lt_ratFloor_add_one y
    grind
  have hltI : ratFloor x < ratFloor y + 1 := by exact_mod_cast hlt
  omega

theorem neumann_product_bound_all_d (k : Nat) (a y : Rat) (ha : 0 < a)
    (hy : ((k + 1 : Nat) : Rat) / 2 ≤ y) :
    a * P_prod (k + 2) (y - ((k + 1 : Nat) : Rat) / 2) / ((fact (k + 2) : Nat) : Rat) ≤
      (H_N_dim k a y : Rat) := by
  induction k generalizing y with
  | zero =>
    have hfact : ((fact 2 : Nat) : Rat) = 2 := by decide
    rw [hfact]
    have hy0 : 0 ≤ y := by grind
    have hb := neumann_base_bound a y ha hy0
    have hP2 : P_prod 2 (y - ((0 + 1 : Nat) : Rat) / 2) = y * y - 1 / 4 := by
      dsimp [P_prod]
      push_cast
      grind
    rw [hP2]
    change (a / 2) * (y * y - 1 / 4) ≤ (H_N_base a y : Rat) at hb
    rw [Rat.div_def] at hb ⊢
    dsimp [H_N_dim]
    grind
  | succ k ih =>
    have hy_half : 1 / 2 ≤ y := by
      have hk1 : (1 : Rat) ≤ ((k + 2 : Nat) : Rat) := by exact_mod_cast (by omega : 1 ≤ k + 2)
      grind
    have hnot : ¬(y < 1 / 2) := by grind
    let L : Rat := y - ((k + 2 : Nat) : Rat) / 2
    have hL : 0 ≤ L := by grind
    let m : Nat := (ratFloor L).toNat
    let M : Nat := (ratFloor (y - 1 / 2)).toNat
    have hm_le_M : m ≤ M := by
      have hL_le : L ≤ y - 1 / 2 := by
        have hk : (1 : Rat) ≤ ((k + 2 : Nat) : Rat) := by exact_mod_cast (by omega : 1 ≤ k + 2)
        grind
      have hfl := floor_le_floor hL_le
      have hm_nn : 0 ≤ ratFloor L := ratFloor_nonneg hL
      have hM_nn : 0 ≤ ratFloor (y - 1 / 2) := ratFloor_nonneg (by grind)
      omega
    have hrec : H_N_dim (k + 1) a y =
        sumToNat (fun j => H_N_dim k a (y - 1 / 2 - (j : Rat))) (M + 1) := by
      dsimp [H_N_dim]
      simp [hnot, M]
    have hmono : sumToNat (fun j => H_N_dim k a (y - 1 / 2 - (j : Rat))) (m + 1) ≤
        H_N_dim (k + 1) a y := by
      rw [hrec]
      exact sumToNat_mono_prefix _ (by omega)
    have hmono_rat : (sumToNat (fun j => H_N_dim k a (y - 1 / 2 - (j : Rat))) (m + 1) : Rat) ≤
        (H_N_dim (k + 1) a y : Rat) := by exact_mod_cast hmono
    rw [sumToNat_cast] at hmono_rat
    have hm_nn : 0 ≤ ratFloor L := ratFloor_nonneg hL
    have hm_cast : (m : Rat) = (ratFloor L : Rat) := toNat_cast_of_nonneg hm_nn
    have hterm : ∀ j, j < m + 1 →
        (a / ((fact (k + 2) : Nat) : Rat)) * P_prod (k + 2) (L - (j : Rat)) ≤
          (H_N_dim k a (y - 1 / 2 - (j : Rat)) : Rat) := by
      intro j hj
      have hj_le : (j : Rat) ≤ (m : Rat) := by
        have : j ≤ m := by omega
        exact_mod_cast this
      have hfl := ratFloor_le L
      have hLj : 0 ≤ L - (j : Rat) := by grind
      have harg : ((k + 1 : Nat) : Rat) / 2 ≤ y - 1 / 2 - (j : Rat) := by
        have hcast : ((k + 2 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by
          push_cast
          grind
        grind
      have hih := ih (y - 1 / 2 - (j : Rat)) harg
      have hL_eq : y - 1 / 2 - (j : Rat) - ((k + 1 : Nat) : Rat) / 2 = L - (j : Rat) := by
        have hcast : ((k + 2 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by
          push_cast
          grind
        grind
      rw [hL_eq] at hih
      rw [Rat.div_def, Rat.div_def] at hih ⊢
      grind
    have hsum_le := sumToRat_le (m + 1) hterm
    rw [sumToRat_scale] at hsum_le
    have hP_le := sum_P_prod_ge (k + 2) L hL
    have hf2_pos : (0 : Rat) < ((fact (k + 2) : Nat) : Rat) := by
      exact_mod_cast fact_pos (k + 2)
    have hc_nn : 0 ≤ a / ((fact (k + 2) : Nat) : Rat) :=
      rat_div_nonneg (by grind) hf2_pos
    have hmul := mul_le_mul_of_nonneg_left hP_le hc_nn
    have hprod : (a / ((fact (k + 2) : Nat) : Rat)) * (P_prod (k + 3) L / ((k + 3 : Nat) : Rat)) =
        a * P_prod (k + 3) L / ((fact (k + 3) : Nat) : Rat) := by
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

def C_p (p : Nat) : Rat := ((p : Rat) * ((p : Rat) * (p : Rat) - 1)) / 24

theorem C_p_vals :
    C_p 2 = 1 / 4 ∧ C_p 3 = 1 ∧ C_p 4 = 5 / 2 ∧ C_p 5 = 5 := by
  dsimp [C_p]
  grind

theorem P_prod_sharp_d3 (y : Rat) :
    y ^ 2 - C_p 2 = P_prod 2 (y - 1 / 2) := by
  dsimp [C_p, P_prod]
  grind

theorem P_prod_sharp_d4 (y : Rat) :
    y ^ 3 - C_p 3 * y = P_prod 3 (y - 1) := by
  dsimp [C_p, P_prod]
  grind

theorem P_prod_sharp_d5 (y : Rat) :
    y ^ 4 - C_p 4 * y ^ 2 ≤ P_prod 4 (y - 3 / 2) := by
  have h : P_prod 4 (y - 3 / 2) - (y ^ 4 - C_p 4 * y ^ 2) = 9 / 16 := by
    dsimp [C_p, P_prod]
    grind
  grind

theorem P_prod_sharp_d6 (y : Rat) (hy : 0 ≤ y) :
    y ^ 5 - C_p 5 * y ^ 3 ≤ P_prod 5 (y - 2) := by
  have h : P_prod 5 (y - 2) - (y ^ 5 - C_p 5 * y ^ 3) = 4 * y := by
    dsimp [C_p, P_prod]
    grind
  grind

theorem neumann_sharp_y_bound_d4 (a y : Rat) (ha : 0 < a) (hy : 0 ≤ y) :
    a * (y ^ 3 - C_p 3 * y) / 6 ≤ (H_N_dim 1 a y : Rat) := by
  by_cases h1 : 1 ≤ y
  · have hb := neumann_product_bound_all_d 1 a y ha (by grind)
    have hfact : ((fact 3 : Nat) : Rat) = 6 := by decide
    rw [hfact] at hb
    have heq : y - ((1 + 1 : Nat) : Rat) / 2 = y - 1 := by
      push_cast
      grind
    rw [heq, ← P_prod_sharp_d4 y] at hb
    exact hb
  · have hnonpos : y ^ 3 - C_p 3 * y ≤ 0 := by
      have hid : y ^ 3 - C_p 3 * y = y * (y - 1) * (y + 1) := by
        dsimp [C_p]
        grind
      rw [hid]
      have hprod := mul_nonneg hy (mul_nonneg (by grind : 0 ≤ 1 - y) (by grind : 0 ≤ y + 1))
      grind
    have hle0 : a * (y ^ 3 - C_p 3 * y) / 6 ≤ 0 := by
      have hneg : 0 ≤ -(y ^ 3 - C_p 3 * y) := by grind
      have hmul := mul_nonneg (by grind : 0 ≤ a) hneg
      have hdiv := rat_div_nonneg hmul (by grind : (0 : Rat) < 6)
      rw [Rat.div_def] at hdiv ⊢
      grind
    have hnn : (0 : Rat) ≤ (H_N_dim 1 a y : Rat) := by exact_mod_cast Nat.zero_le _
    grind

theorem neumann_sharp_y_bound_d5 (a y : Rat) (ha : 0 < a) (hy : 0 ≤ y) :
    a * (y ^ 4 - C_p 4 * y ^ 2) / 24 ≤ (H_N_dim 2 a y : Rat) := by
  by_cases h1 : 3 / 2 ≤ y
  · have hb := neumann_product_bound_all_d 2 a y ha (by grind)
    have hfact : ((fact 4 : Nat) : Rat) = 24 := by decide
    rw [hfact] at hb
    have heq : y - ((2 + 1 : Nat) : Rat) / 2 = y - 3 / 2 := by
      push_cast
      grind
    rw [heq] at hb
    have hP := P_prod_sharp_d5 y
    have hmul := mul_nonneg (by grind : 0 ≤ a / 24) (by grind : 0 ≤ P_prod 4 (y - 3 / 2) - (y ^ 4 - C_p 4 * y ^ 2))
    rw [Rat.div_def] at hb ⊢
    grind
  · have hnonpos : y ^ 4 - C_p 4 * y ^ 2 ≤ 0 := by
      have hid : y ^ 4 - C_p 4 * y ^ 2 = (y * y) * (y * y - 5 / 2) := by
        dsimp [C_p]
        grind
      rw [hid]
      have hy2 : y * y ≤ 5 / 2 := by
        have := mul_nonneg (by grind : 0 ≤ 3 / 2 - y) (by grind : 0 ≤ 3 / 2 + y)
        grind
      have hprod := mul_nonneg (sq_nonneg y) (by grind : 0 ≤ 5 / 2 - y * y)
      grind
    have hle0 : a * (y ^ 4 - C_p 4 * y ^ 2) / 24 ≤ 0 := by
      have hneg : 0 ≤ -(y ^ 4 - C_p 4 * y ^ 2) := by grind
      have hmul := mul_nonneg (by grind : 0 ≤ a) hneg
      have hdiv := rat_div_nonneg hmul (by grind : (0 : Rat) < 24)
      rw [Rat.div_def] at hdiv ⊢
      grind
    have hnn : (0 : Rat) ≤ (H_N_dim 2 a y : Rat) := by exact_mod_cast Nat.zero_le _
    grind

theorem neumann_sharp_y_bound_d6 (a y : Rat) (ha : 0 < a) (hy : 0 ≤ y) :
    a * (y ^ 5 - C_p 5 * y ^ 3) / 120 ≤ (H_N_dim 3 a y : Rat) := by
  by_cases h1 : 2 ≤ y
  · have hb := neumann_product_bound_all_d 3 a y ha (by grind)
    have hfact : ((fact 5 : Nat) : Rat) = 120 := by decide
    rw [hfact] at hb
    have heq : y - ((3 + 1 : Nat) : Rat) / 2 = y - 2 := by
      push_cast
      grind
    rw [heq] at hb
    have hP := P_prod_sharp_d6 y hy
    have hmul := mul_nonneg (by grind : 0 ≤ a / 120) (by grind : 0 ≤ P_prod 5 (y - 2) - (y ^ 5 - C_p 5 * y ^ 3))
    rw [Rat.div_def] at hb ⊢
    grind
  · have hnonpos : y ^ 5 - C_p 5 * y ^ 3 ≤ 0 := by
      have hid : y ^ 5 - C_p 5 * y ^ 3 = (y ^ 3) * (y * y - 5) := by
        dsimp [C_p]
        grind
      rw [hid]
      have hy2 : y * y ≤ 5 := by
        have := mul_nonneg (by grind : 0 ≤ 2 - y) (by grind : 0 ≤ 2 + y)
        grind
      have hprod := mul_nonneg (pow_nonneg hy 3) (by grind : 0 ≤ 5 - y * y)
      grind
    have hle0 : a * (y ^ 5 - C_p 5 * y ^ 3) / 120 ≤ 0 := by
      have hneg : 0 ≤ -(y ^ 5 - C_p 5 * y ^ 3) := by grind
      have hmul := mul_nonneg (by grind : 0 ≤ a) hneg
      have hdiv := rat_div_nonneg hmul (by grind : (0 : Rat) < 120)
      rw [Rat.div_def] at hdiv ⊢
      grind
    have hnn : (0 : Rat) ≤ (H_N_dim 3 a y : Rat) := by exact_mod_cast Nat.zero_le _
    grind

end SphericalWedgesAllD
