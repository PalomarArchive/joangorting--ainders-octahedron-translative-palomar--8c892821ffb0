module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Real Complex MeasureTheory Filter
open scoped FourierTransform

@[expose] public section

namespace Octahedron

/-- Physicist Hermite polynomials H_n(y): H_0 = 1, H_1 = 2y, H_{n+2} = 2y H_{n+1} - 2(n+1) H_n. -/
noncomputable def hermitePhys : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => 2 * y
  | n + 2, y => 2 * y * hermitePhys (n + 1) y - 2 * ((n + 1 : ℕ) : ℝ) * hermitePhys n y

lemma hermitePhys_zero (y : ℝ) : hermitePhys 0 y = 1 := rfl
lemma hermitePhys_one (y : ℝ) : hermitePhys 1 y = 2 * y := rfl
lemma hermitePhys_succ_succ (n : ℕ) (y : ℝ) :
    hermitePhys (n + 2) y = 2 * y * hermitePhys (n + 1) y - 2 * ((n + 1 : ℕ) : ℝ) * hermitePhys n y := rfl

lemma hasDerivAt_hermitePhys : ∀ (n : ℕ) (y : ℝ),
    HasDerivAt (hermitePhys n) (if n = 0 then 0 else 2 * (n : ℝ) * hermitePhys (n - 1) y) y
  | 0, y => by simp [hermitePhys, hasDerivAt_const]
  | 1, y => by
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, Nat.sub_self, hermitePhys_zero]
    have h : HasDerivAt (fun t : ℝ => 2 * t) (2 * 1) y := (hasDerivAt_id y).const_mul (2 : ℝ)
    simpa [hermitePhys] using h
  | n + 2, y => by
    have ih1 : HasDerivAt (hermitePhys (n + 1)) (2 * ((n + 1 : ℕ) : ℝ) * hermitePhys n y) y := by
      simpa using hasDerivAt_hermitePhys (n + 1) y
    have ih0 := hasDerivAt_hermitePhys n y
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    have h2y : HasDerivAt (fun t : ℝ => 2 * t) (2 * 1) y := (hasDerivAt_id y).const_mul (2 : ℝ)
    have hmul : HasDerivAt (fun t : ℝ => (2 * t) * hermitePhys (n + 1) t)
        ((2 * 1) * hermitePhys (n + 1) y + (2 * y) * (2 * ((n + 1 : ℕ) : ℝ) * hermitePhys n y)) y :=
      h2y.mul ih1
    have hsub : HasDerivAt (fun t : ℝ => 2 * ((n + 1 : ℕ) : ℝ) * hermitePhys n t)
        (2 * ((n + 1 : ℕ) : ℝ) * (if n = 0 then 0 else 2 * (n : ℝ) * hermitePhys (n - 1) y)) y :=
      ih0.const_mul _
    have htot : HasDerivAt (hermitePhys (n + 2))
        (((2 * 1) * hermitePhys (n + 1) y + (2 * y) * (2 * ((n + 1 : ℕ) : ℝ) * hermitePhys n y)) -
         2 * ((n + 1 : ℕ) : ℝ) * (if n = 0 then 0 else 2 * (n : ℝ) * hermitePhys (n - 1) y)) y :=
      hmul.sub hsub
    refine htot.congr_deriv ?_
    cases n with
    | zero =>
      simp [hermitePhys]
      ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hr : hermitePhys (m + 2) y = 2 * y * hermitePhys (m + 1) y - 2 * ((m + 1 : ℕ) : ℝ) * hermitePhys m y :=
        hermitePhys_succ_succ m y
      change 2 * 1 * hermitePhys (m + 2) y + 2 * y * (2 * ((m + 2 : ℕ) : ℝ) * hermitePhys (m + 1) y) -
          2 * ((m + 2 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) * hermitePhys m y) =
          2 * ((m + 3 : ℕ) : ℝ) * hermitePhys (m + 2) y
      rw [hr]
      push_cast
      ring

/-- Complex-valued 1D Hermite eigenfunction ψ_n(x) = H_n(√(2π) x) * exp(-π x^2). -/
noncomputable def psi (n : ℕ) (x : ℝ) : ℂ :=
  ((hermitePhys n (Real.sqrt (2 * Real.pi) * x) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)

lemma hasDerivAt_psi_real (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => hermitePhys n (Real.sqrt (2 * Real.pi) * t) * Real.exp (-Real.pi * t ^ 2))
      (2 * Real.pi * x * (hermitePhys n (Real.sqrt (2 * Real.pi) * x) * Real.exp (-Real.pi * x ^ 2))
        - Real.sqrt (2 * Real.pi) * (hermitePhys (n + 1) (Real.sqrt (2 * Real.pi) * x) * Real.exp (-Real.pi * x ^ 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ => hermitePhys n (Real.sqrt (2 * Real.pi) * t))
      ((if n = 0 then 0 else 2 * (n : ℝ) * hermitePhys (n - 1) (Real.sqrt (2 * Real.pi) * x)) * Real.sqrt (2 * Real.pi)) x := by
    have ha : HasDerivAt (fun t : ℝ => Real.sqrt (2 * Real.pi) * t) (Real.sqrt (2 * Real.pi)) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt (2 * Real.pi))
    exact (hasDerivAt_hermitePhys n (Real.sqrt (2 * Real.pi) * x)).comp x ha
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-Real.pi * t ^ 2))
      (Real.exp (-Real.pi * x ^ 2) * (-2 * Real.pi * x)) x := by
    have hp : HasDerivAt (fun t : ℝ => -Real.pi * t ^ 2) (-2 * Real.pi * x) x := by
      have := ((hasDerivAt_pow 2 x).const_mul (-Real.pi))
      convert this using 1; ring
    exact hp.exp
  refine (h1.mul h2).congr_deriv ?_
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hmul_sq : Real.sqrt (2 * Real.pi) * (2 * (Real.sqrt (2 * Real.pi) * x)) = 4 * Real.pi * x := by
    calc Real.sqrt (2 * Real.pi) * (2 * (Real.sqrt (2 * Real.pi) * x))
        = 2 * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * x := by ring
      _ = 2 * (2 * Real.pi) * x := by rw [hsq]
      _ = 4 * Real.pi * x := by ring
  cases n with
  | zero =>
    simp only [↓reduceIte, zero_mul, zero_add, hermitePhys_zero, hermitePhys_one]
    calc 1 * (Real.exp (-Real.pi * x ^ 2) * (-2 * Real.pi * x))
        = (2 * Real.pi * x - 4 * Real.pi * x) * Real.exp (-Real.pi * x ^ 2) := by ring
      _ = (2 * Real.pi * x - Real.sqrt (2 * Real.pi) * (2 * (Real.sqrt (2 * Real.pi) * x))) * Real.exp (-Real.pi * x ^ 2) := by
          rw [hmul_sq]
      _ = 2 * Real.pi * x * (1 * Real.exp (-Real.pi * x ^ 2)) -
          Real.sqrt (2 * Real.pi) * (2 * (Real.sqrt (2 * Real.pi) * x) * Real.exp (-Real.pi * x ^ 2)) := by ring
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hr := hermitePhys_succ_succ m (Real.sqrt (2 * Real.pi) * x)
    rw [hr]
    calc 2 * ((m + 1 : ℕ) : ℝ) * hermitePhys m (Real.sqrt (2 * Real.pi) * x) * Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * x ^ 2)
          + hermitePhys (m + 1) (Real.sqrt (2 * Real.pi) * x) * (Real.exp (-Real.pi * x ^ 2) * (-2 * Real.pi * x))
        = (2 * ((m + 1 : ℕ) : ℝ) * hermitePhys m (Real.sqrt (2 * Real.pi) * x) * Real.sqrt (2 * Real.pi)
          + (2 * Real.pi * x - 4 * Real.pi * x) * hermitePhys (m + 1) (Real.sqrt (2 * Real.pi) * x)) * Real.exp (-Real.pi * x ^ 2) := by ring
      _ = (2 * ((m + 1 : ℕ) : ℝ) * hermitePhys m (Real.sqrt (2 * Real.pi) * x) * Real.sqrt (2 * Real.pi)
          + (2 * Real.pi * x - Real.sqrt (2 * Real.pi) * (2 * (Real.sqrt (2 * Real.pi) * x))) * hermitePhys (m + 1) (Real.sqrt (2 * Real.pi) * x)) * Real.exp (-Real.pi * x ^ 2) := by
          rw [hmul_sq]
      _ = _ := by ring

lemma hasDerivAt_psi (n : ℕ) (x : ℝ) :
    HasDerivAt (psi n)
      (((2 * Real.pi * x : ℝ) : ℂ) * psi n x - ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * psi (n + 1) x) x := by
  have h := (hasDerivAt_psi_real n x).ofReal_comp
  refine h.congr_deriv ?_
  simp only [psi]
  push_cast
  ring

lemma differentiable_psi (n : ℕ) : Differentiable ℝ (psi n) :=
  fun x => (hasDerivAt_psi n x).differentiableAt

lemma deriv_psi (n : ℕ) (x : ℝ) :
    deriv (psi n) x = ((2 * Real.pi * x : ℝ) : ℂ) * psi n x - ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * psi (n + 1) x :=
  (hasDerivAt_psi n x).deriv

lemma continuous_hermitePhys : ∀ n : ℕ, Continuous (hermitePhys n)
  | 0 => continuous_const
  | 1 => continuous_const.mul continuous_id
  | n + 2 => ((continuous_const.mul continuous_id).mul (continuous_hermitePhys (n + 1))).sub
      (continuous_const.mul (continuous_hermitePhys n))

lemma continuous_psi (n : ℕ) : Continuous (psi n) := by
  unfold psi
  exact Complex.continuous_ofReal.comp
    (((continuous_hermitePhys n).comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))))

lemma hermitePhys_bound : ∀ n : ℕ, ∃ C > (0 : ℝ), ∀ y : ℝ, |hermitePhys n y| ≤ C * (1 + |y|) ^ n
  | 0 => ⟨1, by positivity, fun y => by simp [hermitePhys]⟩
  | 1 => ⟨2, by positivity, fun y => by
      simp only [hermitePhys, pow_one, abs_mul, Nat.abs_ofNat]
      nlinarith [abs_nonneg y]⟩
  | n + 2 => by
    rcases hermitePhys_bound (n + 1) with ⟨C1, hC1, h1⟩
    rcases hermitePhys_bound n with ⟨C0, hC0, h0⟩
    refine ⟨2 * C1 + 2 * ((n + 1 : ℕ) : ℝ) * C0, by positivity, fun y => ?_⟩
    rw [hermitePhys_succ_succ]
    have htri : |2 * y * hermitePhys (n + 1) y - 2 * ((n + 1 : ℕ) : ℝ) * hermitePhys n y| ≤
        2 * |y| * |hermitePhys (n + 1) y| + 2 * ((n + 1 : ℕ) : ℝ) * |hermitePhys n y| := by
      have := abs_sub (2 * y * hermitePhys (n + 1) y) (2 * ((n + 1 : ℕ) : ℝ) * hermitePhys n y)
      calc _ ≤ |2 * y * hermitePhys (n + 1) y| + |2 * ((n + 1 : ℕ) : ℝ) * hermitePhys n y| := this
        _ = 2 * |y| * |hermitePhys (n + 1) y| + 2 * ((n + 1 : ℕ) : ℝ) * |hermitePhys n y| := by
          have hpos : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by positivity
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hpos]
    have hge1 : (1 : ℝ) ≤ 1 + |y| := by linarith [abs_nonneg y]
    have hy : |y| ≤ 1 + |y| := by linarith
    have hp1 : (1 + |y|) ^ n ≤ (1 + |y|) ^ (n + 2) := pow_le_pow_right₀ hge1 (by omega)
    have hterm1 : 2 * |y| * |hermitePhys (n + 1) y| ≤ 2 * C1 * (1 + |y|) ^ (n + 2) := by
      calc 2 * |y| * |hermitePhys (n + 1) y|
          ≤ 2 * (1 + |y|) * (C1 * (1 + |y|) ^ (n + 1)) := by gcongr; exact h1 y
        _ = 2 * C1 * (1 + |y|) ^ (n + 2) := by ring
    have hterm2 : 2 * ((n + 1 : ℕ) : ℝ) * |hermitePhys n y| ≤
        2 * ((n + 1 : ℕ) : ℝ) * C0 * (1 + |y|) ^ (n + 2) := by
      calc 2 * ((n + 1 : ℕ) : ℝ) * |hermitePhys n y|
          ≤ 2 * ((n + 1 : ℕ) : ℝ) * (C0 * (1 + |y|) ^ n) := by gcongr; exact h0 y
        _ ≤ 2 * ((n + 1 : ℕ) : ℝ) * (C0 * (1 + |y|) ^ (n + 2)) := by gcongr
        _ = 2 * ((n + 1 : ℕ) : ℝ) * C0 * (1 + |y|) ^ (n + 2) := by ring
    linarith

lemma pow_mul_exp_neg_le (k : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |x| ^ k * Real.exp (-a * x ^ 2) ≤ (1 + (Nat.factorial k : ℝ) / a ^ k) := by
  have hu : 0 ≤ a * x ^ 2 := by positivity
  have hexp : (a * x ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (a * x ^ 2) :=
    Real.pow_div_factorial_le_exp (a * x ^ 2) hu k
  have hpos : (0 : ℝ) < Real.exp (a * x ^ 2) := Real.exp_pos _
  have h1 : |x| ^ (2 * k) * Real.exp (-a * x ^ 2) ≤ (Nat.factorial k : ℝ) / a ^ k := by
    rw [pow_mul, sq_abs, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have h2 : (x ^ 2) ^ k * a ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (a * x ^ 2) := by
      have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
      have hmul := (div_le_iff₀ hfac).mp hexp
      calc (x ^ 2) ^ k * a ^ k = (a * x ^ 2) ^ k := by rw [mul_pow, mul_comm]
        _ ≤ Real.exp (a * x ^ 2) * (Nat.factorial k : ℝ) := hmul
        _ = (Nat.factorial k : ℝ) * Real.exp (a * x ^ 2) := mul_comm _ _
    have ha_k : (0 : ℝ) < a ^ k := pow_pos ha k
    rw [div_mul_eq_mul_div, le_div_iff₀ ha_k]
    exact h2
  have h0 : Real.exp (-a * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hle : |x| ^ k ≤ 1 + |x| ^ (2 * k) := by
    by_cases hx : |x| ≤ 1
    · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      linarith [pow_nonneg (abs_nonneg x) (2 * k)]
    · have hx' : 1 < |x| := lt_of_not_ge hx
      have : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hx'.le (by omega)
      linarith
  have he : 0 ≤ Real.exp (-a * x ^ 2) := (Real.exp_pos _).le
  nlinarith

lemma psi_norm_le_const_exp_half (n : ℕ) :
    ∃ M > (0 : ℝ), ∀ x : ℝ, ‖psi n x‖ ≤ M * Real.exp (-(Real.pi / 2) * x ^ 2) := by
  rcases hermitePhys_bound n with ⟨C, hC, hbound⟩
  let A : ℝ := max 1 (Real.sqrt (2 * Real.pi))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAs : Real.sqrt (2 * Real.pi) ≤ A := le_max_right _ _
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  let B : ℝ := 1 + (Nat.factorial n : ℝ) / (Real.pi / 2) ^ n
  refine ⟨C * (2 * A) ^ n * (2 * B), by positivity, fun x => ?_⟩
  have hnorm : ‖psi n x‖ = |hermitePhys n (Real.sqrt (2 * Real.pi) * x)| * Real.exp (-Real.pi * x ^ 2) := by
    simp only [psi, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos (-Real.pi * x ^ 2))]
  rw [hnorm]
  have h1 : |hermitePhys n (Real.sqrt (2 * Real.pi) * x)| ≤ C * (2 * A) ^ n * (1 + |x| ^ n) := by
    have hb := hbound (Real.sqrt (2 * Real.pi) * x)
    have harg : 1 + |Real.sqrt (2 * Real.pi) * x| ≤ A * (1 + |x|) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [abs_nonneg x]
    have hpow1 : (1 + |Real.sqrt (2 * Real.pi) * x|) ^ n ≤ A ^ n * (1 + |x|) ^ n := by
      calc (1 + |Real.sqrt (2 * Real.pi) * x|) ^ n
          ≤ (A * (1 + |x|)) ^ n := pow_le_pow_left₀ (by positivity) harg n
        _ = A ^ n * (1 + |x|) ^ n := mul_pow _ _ _
    have hpow2 : (1 + |x|) ^ n ≤ 2 ^ n * (1 + |x| ^ n) := by
      have hm : 1 + |x| ≤ 2 * max 1 |x| := by
        have := le_max_left (1 : ℝ) |x|
        have := le_max_right (1 : ℝ) |x|
        linarith
      calc (1 + |x|) ^ n ≤ (2 * max 1 |x|) ^ n := pow_le_pow_left₀ (by positivity) hm n
        _ = 2 ^ n * (max 1 |x|) ^ n := mul_pow _ _ _
        _ ≤ 2 ^ n * (1 + |x| ^ n) := by
          gcongr
          rcases le_total (1 : ℝ) |x| with hle | hle
          · rw [max_eq_right hle]; linarith
          · rw [max_eq_left hle]; simp [pow_nonneg (abs_nonneg x) n]
    calc |hermitePhys n (Real.sqrt (2 * Real.pi) * x)|
        ≤ C * (1 + |Real.sqrt (2 * Real.pi) * x|) ^ n := hb
      _ ≤ C * (A ^ n * (1 + |x|) ^ n) := by gcongr
      _ ≤ C * (A ^ n * (2 ^ n * (1 + |x| ^ n))) := by gcongr
      _ = C * (2 * A) ^ n * (1 + |x| ^ n) := by rw [mul_pow]; ring
  have hsplit : Real.exp (-Real.pi * x ^ 2) =
      Real.exp (-(Real.pi / 2) * x ^ 2) * Real.exp (-(Real.pi / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hB : (1 + |x| ^ n) * Real.exp (-(Real.pi / 2) * x ^ 2) ≤ 2 * B := by
    have hle1 : Real.exp (-(Real.pi / 2) * x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg x])
    have hle2 := pow_mul_exp_neg_le n (by positivity : (0 : ℝ) < Real.pi / 2) x
    have hB1 : 1 ≤ B := by
      dsimp [B]
      linarith [div_nonneg (Nat.cast_nonneg (Nat.factorial n))
        (pow_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2) n)]
    nlinarith
  rw [hsplit]
  have he : 0 ≤ Real.exp (-(Real.pi / 2) * x ^ 2) := (Real.exp_pos _).le
  calc |hermitePhys n (Real.sqrt (2 * Real.pi) * x)| *
        (Real.exp (-(Real.pi / 2) * x ^ 2) * Real.exp (-(Real.pi / 2) * x ^ 2))
      ≤ (C * (2 * A) ^ n * (1 + |x| ^ n)) *
        (Real.exp (-(Real.pi / 2) * x ^ 2) * Real.exp (-(Real.pi / 2) * x ^ 2)) := by gcongr
    _ = C * (2 * A) ^ n * ((1 + |x| ^ n) * Real.exp (-(Real.pi / 2) * x ^ 2)) *
        Real.exp (-(Real.pi / 2) * x ^ 2) := by ring
    _ ≤ C * (2 * A) ^ n * (2 * B) * Real.exp (-(Real.pi / 2) * x ^ 2) := by gcongr

lemma integrable_psi (n : ℕ) : Integrable (psi n) := by
  rcases psi_norm_le_const_exp_half n with ⟨M, hM, hle⟩
  have hint : Integrable (fun x : ℝ => M * Real.exp (-(Real.pi / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < Real.pi / 2)).const_mul M
  exact hint.mono' (continuous_psi n).aestronglyMeasurable (Filter.Eventually.of_forall hle)

lemma integrable_x_smul_psi (n : ℕ) : Integrable (fun x : ℝ => x • psi n x) := by
  rcases psi_norm_le_const_exp_half n with ⟨M, hM, hle⟩
  let B1 : ℝ := 1 + (Nat.factorial 1 : ℝ) / (Real.pi / 4) ^ 1
  have hint : Integrable (fun x : ℝ => (M * B1) * Real.exp (-(Real.pi / 4) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < Real.pi / 4)).const_mul (M * B1)
  refine hint.mono' ((continuous_id.smul (continuous_psi n)).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := hle x
  have hsplit : Real.exp (-(Real.pi / 2) * x ^ 2) =
      Real.exp (-(Real.pi / 4) * x ^ 2) * Real.exp (-(Real.pi / 4) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : |x| * Real.exp (-(Real.pi / 4) * x ^ 2) ≤ B1 := by
    simpa [B1] using pow_mul_exp_neg_le 1 (by positivity : (0 : ℝ) < Real.pi / 4) x
  have he : 0 ≤ Real.exp (-(Real.pi / 4) * x ^ 2) := (Real.exp_pos _).le
  calc |x| * ‖psi n x‖ ≤ |x| * (M * Real.exp (-(Real.pi / 2) * x ^ 2)) := by gcongr
    _ = M * (|x| * Real.exp (-(Real.pi / 4) * x ^ 2)) * Real.exp (-(Real.pi / 4) * x ^ 2) := by
        rw [hsplit]; ring
    _ ≤ M * B1 * Real.exp (-(Real.pi / 4) * x ^ 2) := by gcongr

lemma integrable_deriv_psi (n : ℕ) : Integrable (deriv (psi n)) := by
  have heq : deriv (psi n) = fun x : ℝ =>
      (((2 * Real.pi : ℝ) : ℂ) * (x • psi n x)) - (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * psi (n + 1) x) := by
    ext x
    rw [deriv_psi]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [heq]
  exact ((integrable_x_smul_psi n).const_mul _).sub ((integrable_psi (n + 1)).const_mul _)

/-- MAIN 1D ANALYTIC THEOREM: 𝓕 (psi n) ξ = (-I)^n * psi n ξ for ALL n : ℕ and ξ : ℝ! -/
theorem fourier_psi : ∀ (n : ℕ), 𝓕 (psi n) = fun ξ : ℝ => (-I) ^ n * psi n ξ
  | 0 => by
    have hg := fourier_gaussian_pi (b := (1 : ℂ)) (by simp)
    ext ξ
    have h0 : psi 0 = fun x : ℝ => Complex.exp (-↑Real.pi * (1 : ℂ) * (x : ℂ) ^ 2) := by
      ext x
      simp only [psi, hermitePhys_zero, one_mul, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [h0, hg]
    simp
  | n + 1 => by
    have ih := fourier_psi n
    have hdf := Real.deriv_fourier (integrable_psi n) (integrable_x_smul_psi n)
    have hfd := Real.fourier_deriv (integrable_psi n) (differentiable_psi n) (integrable_deriv_psi n)
    have hsqrt_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    have hrel : psi (n + 1) = fun x : ℝ =>
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          ((I : ℂ) * ((-2 * ↑Real.pi * I * (x : ℂ)) • psi n x) - deriv (psi n) x) := by
      ext x
      rw [deriv_psi]
      simp only [smul_eq_mul]
      have hI2 : I * I = -1 := Complex.I_mul_I
      have hmid : I * (-2 * ↑Real.pi * I * ↑x * psi n x) = ((2 * Real.pi * x : ℝ) : ℂ) * psi n x := by
        push_cast
        calc I * (-2 * ↑Real.pi * I * ↑x * psi n x)
            = -(I * I) * (2 * ↑Real.pi * ↑x * psi n x) := by ring
          _ = -(-1) * (2 * ↑Real.pi * ↑x * psi n x) := by rw [hI2]
          _ = 2 * ↑Real.pi * ↑x * psi n x := by ring
      rw [hmid]
      have : ((2 * Real.pi * x : ℝ) : ℂ) * psi n x -
          (((2 * Real.pi * x : ℝ) : ℂ) * psi n x - ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * psi (n + 1) x) =
          ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * psi (n + 1) x := by ring
      rw [this, inv_mul_cancel_left₀ hsqrt_ne]
    have hterm1 : Integrable (fun x : ℝ => (-2 * ↑Real.pi * I * (x : ℂ)) • psi n x) := by
      have : (fun x : ℝ => (-2 * ↑Real.pi * I * (x : ℂ)) • psi n x) =
          fun x : ℝ => (-2 * ↑Real.pi * I) * (x • psi n x) := by
        ext x; simp [Complex.real_smul]; ring
      rw [this]
      exact (integrable_x_smul_psi n).const_mul _
    ext ξ
    have hlin1 : 𝓕 (psi (n + 1)) ξ =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          ((I : ℂ) * 𝓕 (fun x : ℝ => (-2 * ↑Real.pi * I * (x : ℂ)) • psi n x) ξ - 𝓕 (deriv (psi n)) ξ) := by
      conv_lhs => rw [hrel]
      simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
      have hsub_int : ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * I) *
          (I * ((-2 * ↑Real.pi * I * ↑x) * psi n x) - deriv (psi n) x) =
          (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * I) * (I * ((-2 * ↑Real.pi * I * ↑x) * psi n x))) -
          (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * I) * deriv (psi n) x) := by
        have hi1 : Integrable (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * ξ) * I) * (I * ((-2 * ↑Real.pi * I * ↑x) * psi n x))) := by
          have : Integrable (fun x : ℝ => I * ((-2 * ↑Real.pi * I * (x : ℂ)) • psi n x)) := hterm1.const_mul I
          refine (this.norm).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
          · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul this.aestronglyMeasurable
          · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; rfl
        have hi2 : Integrable (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * ξ) * I) * deriv (psi n) x) := by
          refine ((integrable_deriv_psi n).norm).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
          · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul (integrable_deriv_psi n).aestronglyMeasurable
          · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        simpa [mul_sub] using integral_sub hi1 hi2
      have hmul_I : ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * I) * (I * ((-2 * ↑Real.pi * I * ↑x) * psi n x)) =
          I * ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * I) * ((-2 * ↑Real.pi * I * ↑x) * psi n x) := by
        rw [← integral_const_mul]; congr 1; ext x; ring
      have hcomb : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * ξ) * I) *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            (I * ((-2 * ↑Real.pi * I * ↑x) * psi n x) - deriv (psi n) x))) =
          fun x : ℝ => ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            (Complex.exp (↑(-2 * Real.pi * x * ξ) * I) *
              (I * ((-2 * ↑Real.pi * I * ↑x) * psi n x) - deriv (psi n) x)) := by
        ext x; ring
      rw [hcomb, integral_const_mul, hsub_int, hmul_I]
    rw [hlin1]
    have h1 := congr_fun hdf.symm ξ
    have h2 := congr_fun hfd ξ
    rw [h1, h2, ih]
    have hderiv_ih : deriv (fun ξ : ℝ => (-I) ^ n * psi n ξ) ξ = (-I) ^ n * deriv (psi n) ξ := by
      have := ((hasDerivAt_psi n ξ).const_mul ((-I) ^ n)).deriv
      rw [← deriv_psi] at this
      exact this
    rw [hderiv_ih, deriv_psi]
    simp only [smul_eq_mul]
    have hnum : I * ((-I) ^ n * (((2 * Real.pi * ξ : ℝ) : ℂ) * psi n ξ - ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * psi (n + 1) ξ)) -
        2 * ↑Real.pi * I * ↑ξ * ((-I) ^ n * psi n ξ) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((-I) ^ (n + 1) * psi (n + 1) ξ) := by
      push_cast
      rw [pow_succ']
      ring
    rw [hnum, inv_mul_cancel_left₀ hsqrt_ne]

/-- 1D decay bound for scaled ψ_m(a * t): O(|t|^{-2}) at cocompact ℝ. -/
lemma psi_scaled_isBigO_rpow (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ => psi m (a * t)) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
  rcases psi_norm_le_const_exp_half m with ⟨M, hM, hle⟩
  let c : ℝ := (Real.pi / 2) * a ^ 2
  have hc : 0 < c := by positivity
  let B2 : ℝ := 1 + (Nat.factorial 2 : ℝ) / c ^ 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨M * B2, ?_⟩
  have hmem : {t : ℝ | t ≠ 0} ∈ cocompact ℝ := by
    rw [mem_cocompact]
    exact ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, fun x hx h0 => hx (by simp [h0])⟩
  filter_upwards [hmem] with t ht
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  have hrpow : |t| ^ (-(2 : ℝ)) = (|t| ^ (2 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg t)]; norm_cast
  rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ht_pos 2)]
  have hp := pow_mul_exp_neg_le 2 hc t
  have harg : -(Real.pi / 2) * (a * t) ^ 2 = -c * t ^ 2 := by dsimp [c]; ring
  calc ‖psi m (a * t)‖ * |t| ^ 2
      ≤ (M * Real.exp (-(Real.pi / 2) * (a * t) ^ 2)) * |t| ^ 2 := by gcongr; exact hle (a * t)
    _ = M * (|t| ^ 2 * Real.exp (-c * t ^ 2)) := by rw [harg]; ring
    _ ≤ M * B2 := by gcongr

/-- 1D Poisson summation on Lℤ for even Hermite eigenfunctions ψ_{2k}! -/
theorem poisson_psi_even (k : ℕ) {L : ℝ} (hL : 0 < L) (y : ℝ) :
    ∑' n : ℤ, psi (2 * k) (y + L * n) =
      ((1 / L : ℝ) : ℂ) * ∑' m : ℤ, (-1 : ℂ) ^ k * psi (2 * k) (m / L) *
        Complex.exp (2 * Real.pi * I * (m : ℂ) * (y : ℂ) / (L : ℂ)) := by
  let g : ℝ → ℂ := fun t => psi (2 * k) (L * t)
  have hg_cont : Continuous g := (continuous_psi (2 * k)).comp (continuous_const.mul continuous_id)
  have hFg : 𝓕 g = fun ξ : ℝ => ((1 / L : ℝ) : ℂ) * ((-1 : ℂ) ^ k * psi (2 * k) (ξ / L)) := by
    ext ξ
    change 𝓕 (fun t : ℝ => psi (2 * k) (L * t)) ξ = _
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
    have hsub : (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * ξ) * I) * psi (2 * k) (L * t)) =
        fun t : ℝ => (fun u : ℝ => Complex.exp (↑(-2 * Real.pi * u * (ξ / L)) * I) * psi (2 * k) u) (L * t) := by
      ext t; congr 3; field_simp [ne_of_gt hL]
    rw [hsub, Measure.integral_comp_mul_left (fun u : ℝ => Complex.exp (↑(-2 * Real.pi * u * (ξ / L)) * I) * psi (2 * k) u) L]
    rw [abs_of_pos (inv_pos.mpr hL)]
    have hft : ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * (ξ / L)) * I) * psi (2 * k) u = 𝓕 (psi (2 * k)) (ξ / L) := by
      simp [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
    rw [hft, fourier_psi (2 * k)]
    have hpow : (-I : ℂ) ^ (2 * k) = (-1 : ℂ) ^ k := by
      rw [pow_mul]; congr 1; simp [Complex.I_sq]
    rw [hpow]
    simp only [Complex.real_smul, Complex.ofReal_inv, one_div]
  have hg_bigO : g =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2 : ℝ))) :=
    psi_scaled_isBigO_rpow (2 * k) hL
  have hFg_bigO : (𝓕 g) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
    rw [hFg]
    have hinv : (0 : ℝ) < L⁻¹ := inv_pos.mpr hL
    have hbase := psi_scaled_isBigO_rpow (2 * k) hinv
    have heq : (fun ξ : ℝ => ((1 / L : ℝ) : ℂ) * ((-1 : ℂ) ^ k * psi (2 * k) (ξ / L))) =
        fun ξ : ℝ => (((1 / L : ℝ) : ℂ) * (-1 : ℂ) ^ k) * psi (2 * k) (L⁻¹ * ξ) := by
      ext ξ; rw [div_eq_inv_mul (a := ξ), ← mul_assoc]
    rw [heq]
    exact hbase.const_mul_left _
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hg_cont (one_lt_two) hg_bigO hFg_bigO (y / L)
  have hLHS : (∑' n : ℤ, g (y / L + n)) = ∑' n : ℤ, psi (2 * k) (y + L * n) := by
    congr 1; ext n; dsimp [g]; congr 1; field_simp [ne_of_gt hL]
  rw [hLHS] at hpois
  rw [hpois, hFg, ← tsum_mul_left]
  congr 1; ext m
  rw [fourier_coe_apply]
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL)
  have hexp : Complex.exp (2 * ↑Real.pi * I * ↑m * ↑(y / L) / ((1 : ℝ) : ℂ)) =
      Complex.exp (2 * ↑Real.pi * I * ↑m * ↑y / ↑L) := by
    congr 1; push_cast; field_simp [hLne]
  dsimp only
  rw [hexp]
  ring


end Octahedron
