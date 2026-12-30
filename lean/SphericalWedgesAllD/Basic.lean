/-!
Zero-Mathlib ordered-field prelude, power/monotonicity helpers, exact rational floor
helpers (`Rat.floor`), and finite summation helpers for `SphericalWedgesAllD`.
-/
namespace SphericalWedgesAllD
open Lean.Grind

class OF (R : Type) extends Field R, LE R, LT R, Std.IsLinearOrder R, OrderedRing R,
  Std.LawfulOrderLT R

instance : OF Rat where

instance (R : Type) [OF R] : NatCast R := Lean.Grind.Semiring.natCast

section
variable {R : Type} [OF R]

theorem sq_nonneg (x : R) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Lean.Grind.OrderedRing.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have h := Lean.Grind.OrderedRing.mul_nonneg hnx hnx
    grind

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Lean.Grind.OrderedRing.mul_nonneg ha hb

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have := mul_nonneg hc (by grind : 0 ≤ b - a)
  grind

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have := mul_nonneg (by grind : 0 ≤ b - a) hc
  grind

theorem pow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => simp [Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ]
    exact mul_nonneg ih hx

theorem pow_le_pow_left {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => simp [Lean.Grind.Semiring.pow_zero]
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]
    have hxn : 0 ≤ x ^ n := pow_nonneg hx n
    have hy : 0 ≤ y := by grind
    have h1 : x ^ n * x ≤ x ^ n * y := by
      have := mul_nonneg hxn (by grind : 0 ≤ y - x)
      grind
    have h2 : x ^ n * y ≤ y ^ n * y := by
      have := mul_nonneg (by grind : 0 ≤ y ^ n - x ^ n) hy
      grind
    grind

theorem le_of_sq_le_sq {u v : R} (_hu : 0 ≤ u) (hv : 0 ≤ v) (hsq : u * u ≤ v * v) : u ≤ v := by
  by_cases huv : u ≤ v
  · exact huv
  · have hvu : v < u := by grind
    have hprod : 0 < (u - v) * (u + v) := by
      have h0 := mul_nonneg (show 0 ≤ u - v by grind) (show 0 ≤ u + v by grind)
      by_cases hz : (u - v) * (u + v) = 0
      · have : u - v = 0 ∨ u + v = 0 := by grind
        grind
      · grind
    have : v * v < u * u := by grind
    grind

theorem le_of_cube_le_cube {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcube : u * u * u ≤ v * v * v) : u ≤ v := by
  by_cases huv : u ≤ v
  · exact huv
  · have hvu : v < u := by grind
    have hlt : 0 < u - v := by grind
    have huu : 0 < u * u := by
      by_cases hz : u * u = 0
      · have : u = 0 := by grind
        grind
      · have := sq_nonneg u
        grind
    have huv0 : 0 ≤ u * v := mul_nonneg hu hv
    have hvv0 : 0 ≤ v * v := sq_nonneg v
    have hsum_pos : 0 < u * u + u * v + v * v := by
      have : 0 ≤ u * v + v * v := by grind
      grind
    have hprod : 0 < (u - v) * (u * u + u * v + v * v) := by
      have h0 := mul_nonneg (by grind : 0 ≤ u - v) (by grind : 0 ≤ u * u + u * v + v * v)
      by_cases hz : (u - v) * (u * u + u * v + v * v) = 0
      · have : u - v = 0 ∨ u * u + u * v + v * v = 0 := by grind
        grind
      · grind
    have hdiff : (u - v) * (u * u + u * v + v * v) = u * u * u - v * v * v := by grind
    grind

theorem lt_of_cube_lt_cube {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcube : u * u * u < v * v * v) : u < v := by
  by_cases huv : u < v
  · exact huv
  · have hvu : v ≤ u := by grind
    have h1 : v * v ≤ u * u := by
      have := mul_nonneg (by grind : 0 ≤ u - v) (by grind : 0 ≤ u + v)
      grind
    have h2 : v * v * v ≤ u * u * u := by
      have h3 : 0 ≤ (u * u - v * v) * v := mul_nonneg (by grind) hv
      have h4 : 0 ≤ u * u * (u - v) := mul_nonneg (sq_nonneg u) (by grind)
      grind
    grind

end

theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b := mul_nonneg (by grind) (by grind)
  by_cases hzero : a * b = 0
  · have ha1 : a⁻¹ * a = 1 := Rat.inv_mul_cancel a (by grind)
    have : b = 0 := by grind
    grind
  · grind

theorem rat_pow_pos {x : Rat} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]; grind
  | succ n ih =>
    rw [Rat.pow_succ]
    exact rat_mul_pos ih hx

theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by grind

theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by grind

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  have hinv : 0 < b⁻¹ := by
    by_cases hle : b⁻¹ ≤ 0
    · have := mul_nonneg (by grind : 0 ≤ b) (by grind : 0 ≤ -b⁻¹)
      have h1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
      grind
    · grind
  exact rat_mul_pos ha hinv

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  have hinv : 0 < b⁻¹ := by
    by_cases hle : b⁻¹ ≤ 0
    · have := mul_nonneg (by grind : 0 ≤ b) (by grind : 0 ≤ -b⁻¹)
      have h1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
      grind
    · grind
  exact mul_nonneg ha (by grind)

theorem rat_div_le_div_of_le {a b c : Rat} (hc : 0 < c) (hab : a ≤ b) : a / c ≤ b / c := by
  have h : 0 ≤ (b - a) / c := rat_div_nonneg (by grind) hc
  have heq : b / c - a / c = (b - a) / c := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  grind

theorem rat_div_eq_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  have hb1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hb
  have hd1 : d * d⁻¹ = 1 := Rat.mul_inv_cancel d hd
  rw [Rat.div_def, Rat.div_def]
  grind

/-! ### Exact rational floor helpers -/

def ratFloor (q : Rat) : Int := q.floor

theorem ratFloor_le (q : Rat) : (ratFloor q : Rat) ≤ q :=
  Rat.floor_le q

theorem lt_ratFloor_add_one (q : Rat) : q < (ratFloor q : Rat) + 1 := by
  have h := Rat.lt_floor_add_one q
  dsimp [ratFloor]
  push_cast at h
  exact h

theorem ratFloor_nonneg {q : Rat} (hq : 0 ≤ q) : 0 ≤ ratFloor q := by
  have hlt : ((-1 : Int) : Rat) < (ratFloor q : Rat) := by
    have h := lt_ratFloor_add_one q
    have h1 : ((-1 : Int) : Rat) = -1 := by decide
    rw [h1]
    grind
  have hltI : (-1 : Int) < ratFloor q := by exact_mod_cast hlt
  omega

theorem toNat_cast_of_nonneg {k : Int} (hk : 0 ≤ k) : ((k.toNat : Nat) : Rat) = (k : Rat) := by
  have : (k.toNat : Int) = k := Int.toNat_of_nonneg hk
  exact_mod_cast this

/-! ### Finite summation helpers -/

def sumToRat (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumToRat f n + f n

theorem sumToRat_congr {f g : Nat → Rat} (n : Nat) (h : ∀ k, k < n → f k = g k) :
    sumToRat f n = sumToRat g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumToRat]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sumToRat_add (f g : Nat → Rat) (n : Nat) :
    sumToRat (fun k => f k + g k) n = sumToRat f n + sumToRat g n := by
  induction n with
  | zero => simp [sumToRat]; grind
  | succ n ih =>
    simp only [sumToRat, ih]
    grind

theorem sumToRat_sub (f g : Nat → Rat) (n : Nat) :
    sumToRat (fun k => f k - g k) n = sumToRat f n - sumToRat g n := by
  induction n with
  | zero => simp [sumToRat]; grind
  | succ n ih =>
    simp only [sumToRat, ih]
    grind

theorem sumToRat_scale (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumToRat (fun k => c * f k) n = c * sumToRat f n := by
  induction n with
  | zero => simp [sumToRat]
  | succ n ih =>
    simp only [sumToRat, ih]
    grind

theorem sumToRat_le {f g : Nat → Rat} (n : Nat) (h : ∀ k, k < n → f k ≤ g k) :
    sumToRat f n ≤ sumToRat g n := by
  induction n with
  | zero => simp [sumToRat]
  | succ n ih =>
    simp only [sumToRat]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    grind

theorem sumToRat_telescope (f : Nat → Rat) (n : Nat) :
    sumToRat (fun k => f (k + 1) - f k) n = f n - f 0 := by
  induction n with
  | zero => simp [sumToRat]; grind
  | succ n ih =>
    simp only [sumToRat, ih]
    grind

theorem sumToRat_telescope_rev (f : Nat → Rat) (n : Nat) :
    sumToRat (fun k => f k - f (k + 1)) n = f 0 - f n := by
  induction n with
  | zero => simp [sumToRat]; grind
  | succ n ih =>
    simp only [sumToRat, ih]
    grind

def sumToNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumToNat f n + f n

theorem sumToNat_cast (f : Nat → Nat) (n : Nat) :
    (sumToNat f n : Rat) = sumToRat (fun k => (f k : Rat)) n := by
  induction n with
  | zero => simp [sumToNat, sumToRat]
  | succ n ih =>
    simp only [sumToNat, sumToRat]
    push_cast
    rw [ih]

theorem sumToNat_add (f g : Nat → Nat) (n : Nat) :
    sumToNat (fun k => f k + g k) n = sumToNat f n + sumToNat g n := by
  induction n with
  | zero => simp [sumToNat]
  | succ n ih =>
    simp only [sumToNat]
    omega

theorem sumToNat_mono_prefix (f : Nat → Nat) {m n : Nat} (hmn : m ≤ n) :
    sumToNat f m ≤ sumToNat f n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [sumToNat]
    omega

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp [fact]
    exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

end SphericalWedgesAllD
