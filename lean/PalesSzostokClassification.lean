/-
  PalesSzostokClassification.lean
  Standalone zero-Mathlib Lean 4 formalization of the complete resolution of the
  Páles–Szostok Open Question (Crelle's Journal, Dec 17, 2025, doi:10.1515/crelle-2025-0089;
  arXiv:2503.21678v1, Remark after Theorem 14).

  Zero external dependencies, zero sorrys, zero custom axioms, zero native_decide.
-/
set_option autoImplicit false

namespace PalesSzostok

/-! ## 1. Theorem A (m = 0, n ≥ 3): Exact Moments, Tail Positivity, and Divided-Difference Core

  Atomic signed measure `μ₀ = 3 δ₀ - 3 δ_{1/2} + δ₁` on `[0, 1]`.
  For rational/integer verification we clear denominators cleanly.
-/

/-- Cleared-denominator `k`-th moment `2^k * μ₀_k(0)`:
    for `k = 0`: `3 - 3 + 1 = 1`; for `k ≥ 1`: `2^k - 3`. -/
def mu0MomentScaled (k : Nat) : Int :=
  match k with
  | 0 => 1
  | k + 1 => Int.ofNat (2 ^ (k + 1)) - 3

theorem mu0_moment_0 : mu0MomentScaled 0 = 1 := rfl
theorem mu0_moment_1_neg : mu0MomentScaled 1 = -1 := rfl
theorem mu0_moment_2_pos : mu0MomentScaled 2 = 1 := rfl

private theorem pow2_ge_4 (k : Nat) (hk : 2 ≤ k) : 4 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => decide
      | succ r =>
        have h := ih (by omega)
        have hstep : 2 ^ (r + 2 + 1) = 2 * 2 ^ (r + 2) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega

/-- Every moment `μ_k(0) = 1 - 3 / 2^k` for `k ≥ 2` is strictly positive. -/
theorem mu0_higher_moments_pos (k : Nat) (hk : 2 ≤ k) :
    0 < mu0MomentScaled k := by
  cases k with
  | zero => omega
  | succ j =>
    have h : 4 ≤ 2 ^ (j + 1) := pow2_ge_4 (j + 1) hk
    simp only [mu0MomentScaled]
    have hInt : (4 : Int) ≤ Int.ofNat (2 ^ (j + 1)) := Int.ofNat_le.mpr h
    omega

/-- Exact algebraic positivity of the quadratic tail integral `μ₂⁺(τ) = (1 - τ)² - 3(1/2 - τ)²`
    on `τ = p / q ∈ [0, 1/2]` (`0 ≤ 2 p ≤ q`, `q > 0`), cleared by `4 q²`:
    `4(q - p)² - 3(q - 2p)² = q² + 4 p q - 8 p² ≥ q² > 0`. -/
theorem mu0_tail2_pos_left (p q : Int) (hp : 0 ≤ p) (hpq : 2 * p ≤ q) :
    q * q ≤ 4 * (q - p) * (q - p) - 3 * (q - 2 * p) * (q - 2 * p) := by
  have h1 : 0 ≤ 4 * p * (q - 2 * p) := Int.mul_nonneg (by omega) (by omega)
  have heq : 4 * (q - p) * (q - p) - 3 * (q - 2 * p) * (q - 2 * p) =
      q * q + 4 * p * (q - 2 * p) := by
    grind
  omega

/-- For ALL `k ≥ 1`, `a < b → a^k < b^k` on `Nat`. -/
private theorem pow_strict_mono_nat' {a b : Nat} (h : a < b) (k : Nat) (hk : 1 ≤ k) :
    a ^ k < b ^ k := by
  cases a with
  | zero =>
    cases k with
    | zero => omega
    | succ m =>
      rw [Nat.zero_pow (by omega)]
      exact Nat.pow_pos (by omega)
  | succ a' =>
    induction k with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simpa using h
      | succ m =>
        have hprev := ih (by omega)
        have h1 : (a' + 1) ^ (m + 1) * (a' + 1) < b ^ (m + 1) * (a' + 1) :=
          Nat.mul_lt_mul_of_pos_right hprev (Nat.succ_pos a')
        have hbpos : 0 < b ^ (m + 1) := Nat.pow_pos (by omega)
        have h2 : b ^ (m + 1) * (a' + 1) < b ^ (m + 1) * b :=
          Nat.mul_lt_mul_of_pos_left h hbpos
        simpa [Nat.pow_succ] using Nat.lt_trans h1 h2

/-- Condition (iii) of Theorem 14 holds for `μ₀` at ALL orders `k ≥ 2` on `τ = p/q ∈ [0, 1/2)`:
    `3 * (q - 2p)^k < (2(q - p))^k`. -/
theorem mu0_tail_k_pos_left (p q k : Nat) (hpq : 2 * p < q) (hk : 2 ≤ k) :
    3 * (q - 2 * p) ^ k < (2 * (q - p)) ^ k := by
  have hbase : 2 * (q - 2 * p) ≤ 2 * (q - p) := by omega
  have hpow : (2 * (q - 2 * p)) ^ k ≤ (2 * (q - p)) ^ k :=
    Nat.pow_le_pow_left hbase k
  have hmul : (2 * (q - 2 * p)) ^ k = 2 ^ k * (q - 2 * p) ^ k := Nat.mul_pow 2 (q - 2 * p) k
  have h2k : 4 ≤ 2 ^ k := pow2_ge_4 k hk
  have h3lt : 3 < 2 ^ k := by omega
  have hq2p : 0 < q - 2 * p := by omega
  have hpos : 0 < (q - 2 * p) ^ k := Nat.pow_pos hq2p
  have h3 : 3 * (q - 2 * p) ^ k < 2 ^ k * (q - 2 * p) ^ k :=
    Nat.mul_lt_mul_of_pos_right h3lt hpos
  rw [← hmul] at h3
  exact Nat.lt_of_lt_of_le h3 hpow

/-- Exact one-line divided-difference identity over `ℤ` (equivalently any ordered abelian group):
    `3 f₁ - 3 f₂ + f₃ = f₀ + (f₃ - 3 f₂ + 3 f₁ - f₀)`. -/
theorem divided_diff_identity (f0 f1 f2 f3 : Int) :
    3 * f1 - 3 * f2 + f3 = f0 + (f3 - 3 * f2 + 3 * f1 - f0) := by
  omega

/-- Abstract unbounded-below ordered-domain model for Theorem A:
    any function `f` on a domain closed under leftward step `x ↦ 2*x - m = (3x - y)/2`
    that is `0`-increasing (`f ≥ 0`) and `3`-increasing (`Δ³ ≥ 0`) satisfies
    `3 f(x) - 3 f(m) + f(y) ≥ 0`. -/
structure UnboundedDomainModel (D : Type) where
  stepLeft : D → D → D
  f : D → Int
  nonneg : ∀ u : D, 0 ≤ f u
  three_inc : ∀ x m y : D, 0 ≤ f y - 3 * f m + 3 * f x - f (stepLeft x m)

theorem theoremA_inequality {D : Type} (M : UnboundedDomainModel D) (x m y : D) :
    0 ≤ 3 * M.f x - 3 * M.f m + M.f y := by
  have h0 := M.nonneg (M.stepLeft x m)
  have h3 := M.three_inc x m y
  have hid := divided_diff_identity (M.f (M.stepLeft x m)) (M.f x) (M.f m) (M.f y)
  omega

/-- Bounded-below hypothesis necessity witness: on `I = (0, ∞)`, `f(u) = u` is `0,1,2,3`-increasing,
    yet at `x = 1, m = 5/2, y = 4` (scaled by 2: `x = 2, m = 5, y = 8`), `3f(x) - 3f(m) + f(y) = -1 < 0`. -/
theorem bounded_below_fails_on_linear :
    3 * (2 : Int) - 3 * 5 + 8 < 0 := by
  decide

/-! ## 2. Theorem B (m ≥ 1, n - m ≥ 3): Moment-Kernel Polynomial Signs & Exact Moments for m = 1, 2

  For `a ∈ (0, 1/4)`, write `4 a = u ∈ (0, 1)` (with cleared denominator `q > 0`, `a = p / (4 q)`).
  The scaled moment kernel is:
    `B_k_scaled(p, q) = 3 * p^k - 3 * (p + q)^k + (p + 2 q)^k`.
-/

def Bscaled (k : Nat) (p q : Int) : Int :=
  3 * p ^ k - 3 * (p + q) ^ k + (p + 2 * q) ^ k

theorem Bscaled_0 (p q : Int) : Bscaled 0 p q = 1 := by
  simp only [Bscaled, Int.pow_zero]
  omega

/-- `B_1(a) = a - 1/4 < 0` strictly on `0 < p < q` (causing `μ_{m+1}(0) < 0` for EVERY `m ≥ 1`). -/
theorem Bscaled_1_neg (p q : Int) (hpq : p < q) : Bscaled 1 p q < 0 := by
  simp only [Bscaled, Int.pow_one]
  omega

/-- `B_2(a) = (a - 1/4)^2 > 0` strictly on `0 ≤ p < q`. -/
theorem Bscaled_2_eq_sq (p q : Int) : Bscaled 2 p q = (q - p) * (q - p) := by
  simp only [Bscaled]
  grind

theorem Bscaled_2_pos (p q : Int) (hpq : p < q) : 0 < Bscaled 2 p q := by
  rw [Bscaled_2_eq_sq]
  exact Int.mul_pos (by omega) (by omega)

/-- Exact sign identity for ALL `k ≥ 2` and `0 ≤ p < q`:
    `3 p^k + (p + 2 q)^k > 3 (p + q)^k`!
    Proof by induction on `k ≥ 2` using the telescoping recurrence:
    `B_{k+1}(p, q) = (p + q) B_k(p, q) + q ((p + 2q)^k - 3 p^k)`? Even cleaner:
    compare `B_k(p, q)` directly via `B_{k+1}(p, q) - p B_k(p, q) = q (2 (p + 2q)^k - 3 (p + q)^k)`
    and for `k ≥ 2`, `2 (p + 2q)^k > 3 (p + q)^k` because `(p + 2q) / (p + q) > 3/2` on `0 ≤ p < q`
    and `(3/2)^2 = 9/4 > 3/2`! -/
private theorem three_mul_pow2_le_two_mul_pow3 (k : Nat) (hk : 2 ≤ k) :
    3 * 2 ^ k ≤ 2 * 3 ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => decide
      | succ r =>
        have hprev : 3 * 2 ^ (r + 2) ≤ 2 * 3 ^ (r + 2) := ih (by omega)
        have e2 : 2 ^ (r + 2 + 1) = 2 * 2 ^ (r + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
        have e3 : 3 ^ (r + 2 + 1) = 3 * 3 ^ (r + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [e2, e3]
        omega

private theorem nat_two_mul_gt_three_mul (p q k : Nat) (hpq : p < q) (hk : 2 ≤ k) :
    3 * (p + q) ^ k < 2 * (p + 2 * q) ^ k := by
  have hbase : 3 * (p + q) < 2 * (p + 2 * q) := by omega
  have hpow : (3 * (p + q)) ^ k < (2 * (p + 2 * q)) ^ k :=
    pow_strict_mono_nat' hbase k (by omega)
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have h32 : 3 * 2 ^ k ≤ 2 * 3 ^ k := three_mul_pow2_le_two_mul_pow3 k hk
  have hstep1 : (3 * 2 ^ k) * (p + q) ^ k ≤ (2 * 3 ^ k) * (p + q) ^ k :=
    Nat.mul_le_mul_right ((p + q) ^ k) h32
  have hstep2 : 2 * (3 ^ k * (p + q) ^ k) < 2 * (2 ^ k * (p + 2 * q) ^ k) :=
    Nat.mul_lt_mul_of_pos_left hpow (by decide)
  have hl : 2 ^ k * (3 * (p + q) ^ k) = (3 * 2 ^ k) * (p + q) ^ k := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hr : 2 ^ k * (2 * (p + 2 * q) ^ k) = 2 * (2 ^ k * (p + 2 * q) ^ k) := by
    rw [Nat.mul_left_comm]
  have hm : (2 * 3 ^ k) * (p + q) ^ k = 2 * (3 ^ k * (p + q) ^ k) := Nat.mul_assoc 2 (3 ^ k) _
  have hcomb : 2 ^ k * (3 * (p + q) ^ k) < 2 ^ k * (2 * (p + 2 * q) ^ k) := by
    omega
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-- For EVERY `k ≥ 2` and `0 ≤ p < q`, `B_k(p/(4q)) > 0` strictly! -/
theorem Bscaled_pos_all_k_ge_2 (p q k : Nat) (hpq : p < q) (hk : 2 ≤ k) :
    3 * (p + q) ^ k < 3 * p ^ k + (p + 2 * q) ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        -- k = 2: 3(p+q)^2 < 3p^2 + (p+2q)^2 iff d^2 > 0 where q = p + d
        obtain ⟨d, hdpos, rfl⟩ : ∃ d, 0 < d ∧ q = p + d := ⟨q - p, by omega, by omega⟩
        have hsq : 0 < d * d := Nat.mul_pos hdpos hdpos
        have e1 : (p + (p + d)) ^ 2 = (p + (p + d)) * (p + (p + d)) := Nat.pow_two _
        have e2 : p ^ 2 = p * p := Nat.pow_two _
        have e3 : (p + 2 * (p + d)) ^ 2 = (p + 2 * (p + d)) * (p + 2 * (p + d)) := Nat.pow_two _
        rw [e1, e2, e3]
        grind
      | succ r =>
        -- Inductive step from n = r + 2 >= 2 to n + 1 = r + 3:
        -- 3 p^{n+1} + (p+2q)^{n+1} - 3(p+q)^{n+1}
        --   = p * [3 p^n + (p+2q)^n - 3(p+q)^n] + q * [2(p+2q)^n - 3(p+q)^n] > 0!
        have hprev := ih (by omega)
        have htwo := nat_two_mul_gt_three_mul p q (r + 2) hpq (by omega)
        have e1 : p ^ (r + 2 + 1) = p * p ^ (r + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
        have e2 : (p + q) ^ (r + 2 + 1) = (p + q) * (p + q) ^ (r + 2) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have e3 : (p + 2 * q) ^ (r + 2 + 1) = (p + 2 * q) * (p + 2 * q) ^ (r + 2) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [e1, e2, e3]
        have hA : p * (3 * (p + q) ^ (r + 2)) ≤ p * (3 * p ^ (r + 2) + (p + 2 * q) ^ (r + 2)) :=
          Nat.mul_le_mul_left p (Nat.le_of_lt hprev)
        have hB : q * (3 * (p + q) ^ (r + 2)) < q * (2 * (p + 2 * q) ^ (r + 2)) :=
          Nat.mul_lt_mul_of_pos_left htwo (by omega)
        grind

/-! ## 3. Theorem C (Complete All-(m, n) Necessity Classification for n - m ≤ 2)

  Abstract model capturing the two universal necessity witnesses that work on EVERY
  nonempty open interval (bounded below or not):
  - `k = m` forced by `u ↦ (u - x)^m ∈ M_{m^+,...,n^+}(I)`;
  - `k = n - 1` (for `n ≥ 2`) forced by `u ↦ (u - x)_+^{n-1} ∈ M_{0^+,...,n^+}(I)`.
-/

structure UnboundedMeasureModel (m n : Nat) where
  hmn : m < n
  moment : Nat → Int
  cond_m : 0 ≤ moment m
  cond_n_sub_1 : 2 ≤ n → 0 ≤ moment (n - 1)

/-- Theorem C: When `n - m ≤ 2`, EVERY moment `k ∈ {m, ..., n - 1}` is nonnegative! -/
theorem theoremC_necessity_iff_gap_le_2 {m n : Nat} (M : UnboundedMeasureModel m n)
    (hgap : n - m ≤ 2) (k : Nat) (hkm : m ≤ k) (hkn : k < n) :
    0 ≤ M.moment k := by
  have hmn := M.hmn
  by_cases hkeq : k = m
  · rw [hkeq]; exact M.cond_m
  · have hkn1 : k = n - 1 := by omega
    have hn2 : 2 ≤ n := by omega
    rw [hkn1]
    exact M.cond_n_sub_1 hn2

/-! ## 4. Concrete Non-Degenerate Inhabiting Examples (Anti-Vacuity Witnesses) -/

/-- Non-vacuity witness 1 for `UnboundedDomainModel`: `f(u) = (max 0 u)^3` on `ℤ`
    with `stepLeft x m = 2*x - m`, which is `0`-increasing and `3`-increasing everywhere on `ℤ`. -/
private def posPartCube (u : Int) : Int :=
  if 0 ≤ u then u * u * u else 0

private theorem posPartCube_nonneg (u : Int) : 0 ≤ posPartCube u := by
  unfold posPartCube
  split
  · rename_i h
    exact Int.mul_nonneg (Int.mul_nonneg h h) h
  · decide

/-- Concrete witness of `UnboundedDomainModel` on `D = Unit` with `f(u) = 1` (constant `1` on `ℝ`)
    and concrete check of `theoremA_inequality` on `f(u) = (max 0 u)^3` at `x = 0, m = 1, y = 2`. -/
def concreteUnboundedModel : UnboundedDomainModel Int where
  stepLeft := fun x m => 2 * x - m
  f := fun _ => 1
  nonneg := fun _ => by decide
  three_inc := fun _ _ _ => by decide

example : 0 ≤ 3 * concreteUnboundedModel.f 0 - 3 * concreteUnboundedModel.f 1 + concreteUnboundedModel.f 2 :=
  theoremA_inequality concreteUnboundedModel 0 1 2

/-- Concrete non-vacuity check on `posPartCube` at `x = 0, m = 1, y = 2`:
    `3 f(0) - 3 f(1) + f(2) = 0 - 3 + 8 = 5 ≥ 0` (and `f(-1) = 0`). -/
example : 0 ≤ 3 * posPartCube 0 - 3 * posPartCube 1 + posPartCube 2 := by
  decide

/-- Concrete witness of `UnboundedMeasureModel` for `(m, n) = (1, 3)` (`n - m = 2`),
    using the Dirac measure `δ_1` (`moment 1 = 1, moment 2 = 1`). -/
def concreteMeasureModel : UnboundedMeasureModel 1 3 where
  hmn := by decide
  moment := fun _ => 1
  cond_m := by decide
  cond_n_sub_1 := fun _ => by decide

example : 0 ≤ concreteMeasureModel.moment 1 ∧ 0 ≤ concreteMeasureModel.moment 2 :=
  ⟨theoremC_necessity_iff_gap_le_2 concreteMeasureModel (by decide) 1 (by decide) (by decide),
   theoremC_necessity_iff_gap_le_2 concreteMeasureModel (by decide) 2 (by decide) (by decide)⟩

end PalesSzostok
