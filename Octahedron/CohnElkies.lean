module

public import Octahedron.HermiteFourier
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries

open Real Complex MeasureTheory Filter
open scoped BigOperators

@[expose] public section

namespace Octahedron

/-- Real-valued 1D Hermite eigenfunction ψR_n(x) = H_n(√(2π) x) * exp(-π x^2). -/
noncomputable def psiR (n : ℕ) (x : ℝ) : ℝ :=
  hermitePhys n (Real.sqrt (2 * Real.pi) * x) * Real.exp (-Real.pi * x ^ 2)

lemma psi_eq_ofReal_psiR (n : ℕ) (x : ℝ) : psi n x = (psiR n x : ℂ) := rfl

/-- Embed ℤ³ into Fin 3 → ℝ. -/
def intVec (n : ℤ × ℤ × ℤ) : Fin 3 → ℝ
  | ⟨0, _⟩ => (n.1 : ℝ)
  | ⟨1, _⟩ => (n.2.1 : ℝ)
  | ⟨2, _⟩ => (n.2.2 : ℝ)

@[simp] lemma intVec_0 (n : ℤ × ℤ × ℤ) : intVec n 0 = (n.1 : ℝ) := rfl
@[simp] lemma intVec_1 (n : ℤ × ℤ × ℤ) : intVec n 1 = (n.2.1 : ℝ) := rfl
@[simp] lemma intVec_2 (n : ℤ × ℤ × ℤ) : intVec n 2 = (n.2.2 : ℝ) := rfl

lemma summable_norm_psi_shift (m : ℕ) {L : ℝ} (hL : 0 < L) (y : ℝ) :
    Summable (fun n : ℤ => ‖psi m (y + L * n)‖) := by
  have hbig := psi_scaled_isBigO_rpow m hL
  have htend : Tendsto (fun n : ℤ => y / L + (n : ℝ)) cofinite (cocompact ℝ) := by
    have h1 : Tendsto (fun x : ℝ => y / L + x) (cocompact ℝ) (cocompact ℝ) :=
      (Homeomorph.addLeft (y / L)).isClosedEmbedding.tendsto_cocompact
    exact h1.comp Int.tendsto_coe_cofinite
  have hcomp := hbig.comp_tendsto htend
  have hsum_shift : Summable (fun n : ℤ => |y / L + (n : ℝ)| ^ (-(2 : ℝ))) := by
    have hsum_z : Summable (fun n : ℤ => |(n : ℝ)| ^ (-(2 : ℝ))) :=
      Real.summable_abs_int_rpow one_lt_two
    refine summable_of_isBigO hsum_z ?_
    rw [Asymptotics.isBigO_iff]
    refine ⟨4, ?_⟩
    have hlarge : ∀ᶠ n : ℤ in cofinite, 2 * |y / L| ≤ |(n : ℝ)| ∧ 1 ≤ |(n : ℝ)| := by
      have h_atTop := tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite
      have h1 := h_atTop.eventually (eventually_ge_atTop (max (2 * |y / L|) 1))
      filter_upwards [h1] with n hn
      simp only [Function.comp_apply, Real.norm_eq_abs] at hn
      exact ⟨le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn⟩
    filter_upwards [hlarge] with n ⟨hn1, hn2⟩
    have hlow : |(n : ℝ)| / 2 ≤ |y / L + (n : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) (-(y / L))
      simp only [abs_neg, sub_neg_eq_add] at this
      rw [add_comm] at this
      linarith
    have hpos_n : 0 < |(n : ℝ)| := by linarith
    have hpos_s : 0 < |y / L + (n : ℝ)| := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
    norm_cast
    have hsq : |(n : ℝ)| ^ 2 / 4 ≤ |y / L + (n : ℝ)| ^ 2 := by
      have : (|(n : ℝ)| / 2) ^ 2 ≤ |y / L + (n : ℝ)| ^ 2 := by nlinarith
      linarith
    rw [inv_le_iff_one_le_mul₀ (pow_pos hpos_s 2)]
    have : 4 * (|(n : ℝ)| ^ 2)⁻¹ * |y / L + (n : ℝ)| ^ 2 ≥ 1 := by
      have h1 : 4 * |y / L + (n : ℝ)| ^ 2 ≥ |(n : ℝ)| ^ 2 := by linarith
      have hinv : 0 < |(n : ℝ)| ^ 2 := pow_pos hpos_n 2
      calc 4 * (|(n : ℝ)| ^ 2)⁻¹ * |y / L + (n : ℝ)| ^ 2
          = (|(n : ℝ)| ^ 2)⁻¹ * (4 * |y / L + (n : ℝ)| ^ 2) := by ring
        _ ≥ (|(n : ℝ)| ^ 2)⁻¹ * |(n : ℝ)| ^ 2 := by gcongr
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hinv)
    push_cast; linarith
  have hsum_g : Summable (fun n : ℤ => ‖psi m (L * (y / L + (n : ℝ)))‖) :=
    (summable_of_isBigO hsum_shift hcomp).norm
  refine hsum_g.congr fun n => ?_
  congr 2; field_simp [ne_of_gt hL]

lemma summable_norm_psi_dual (k : ℕ) {L : ℝ} (hL : 0 < L) (y : ℝ) :
    Summable (fun m : ℤ => ‖(-1 : ℂ) ^ k * psi (2 * k) (m / L) *
      Complex.exp (2 * Real.pi * I * (m : ℂ) * (y : ℂ) / (L : ℂ))‖) := by
  have hbase := summable_norm_psi_shift (2 * k) (inv_pos.mpr hL) 0
  refine hbase.congr fun m => ?_
  have hexp : ‖Complex.exp (2 * Real.pi * I * (m : ℂ) * (y : ℂ) / (L : ℂ))‖ = 1 := by
    have : 2 * ↑Real.pi * I * (m : ℂ) * (y : ℂ) / (L : ℂ) = ↑(2 * Real.pi * m * y / L) * I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hexp, mul_one, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  congr 2
  rw [zero_add, div_eq_inv_mul]

/-- 3D separable Poisson summation on Lℤ^3 for a single product ψ_{2k1} ⊗ ψ_{2k2} ⊗ ψ_{2k3}. -/
theorem poisson_3d_term (k1 k2 k3 : ℕ) {L : ℝ} (hL : 0 < L) (y : Fin 3 → ℝ) :
    ∑' n : ℤ × ℤ × ℤ,
      psi (2 * k1) (y 0 + L * n.1) * psi (2 * k2) (y 1 + L * n.2.1) * psi (2 * k3) (y 2 + L * n.2.2) =
    ((1 / L ^ 3 : ℝ) : ℂ) * ∑' m : ℤ × ℤ × ℤ,
      ((-1 : ℂ) ^ (k1 + k2 + k3) *
        (psi (2 * k1) (m.1 / L) * psi (2 * k2) (m.2.1 / L) * psi (2 * k3) (m.2.2 / L))) *
        Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ)) := by
  have hs1 := summable_norm_psi_shift (2 * k1) hL (y 0)
  have hs2 := summable_norm_psi_shift (2 * k2) hL (y 1)
  have hs3 := summable_norm_psi_shift (2 * k3) hL (y 2)
  have hs23_norm : Summable (fun p : ℤ × ℤ => ‖psi (2 * k2) (y 1 + L * p.1) * psi (2 * k3) (y 2 + L * p.2)‖) := by
    refine (summable_mul_of_summable_norm hs2.norm hs3.norm).congr fun p => by simp
  have hLHS :
      (∑' n : ℤ × ℤ × ℤ,
        psi (2 * k1) (y 0 + L * n.1) * psi (2 * k2) (y 1 + L * n.2.1) * psi (2 * k3) (y 2 + L * n.2.2)) =
      (∑' n1 : ℤ, psi (2 * k1) (y 0 + L * n1)) *
      ((∑' n2 : ℤ, psi (2 * k2) (y 1 + L * n2)) *
       (∑' n3 : ℤ, psi (2 * k3) (y 2 + L * n3))) := by
    rw [tsum_mul_tsum_of_summable_norm hs2 hs3, tsum_mul_tsum_of_summable_norm hs1 hs23_norm]
    congr 1; ext ⟨n1, n2, n3⟩; ring
  have hd1 := summable_norm_psi_dual k1 hL (y 0)
  have hd2 := summable_norm_psi_dual k2 hL (y 1)
  have hd3 := summable_norm_psi_dual k3 hL (y 2)
  have hd23_norm : Summable (fun p : ℤ × ℤ =>
      ‖((-1 : ℂ) ^ k2 * psi (2 * k2) (p.1 / L) * Complex.exp (2 * Real.pi * I * (p.1 : ℂ) * (y 1 : ℂ) / (L : ℂ))) *
       ((-1 : ℂ) ^ k3 * psi (2 * k3) (p.2 / L) * Complex.exp (2 * Real.pi * I * (p.2 : ℂ) * (y 2 : ℂ) / (L : ℂ)))‖) := by
    refine (summable_mul_of_summable_norm hd2.norm hd3.norm).congr fun p => by simp
  rw [hLHS, poisson_psi_even k1 hL (y 0), poisson_psi_even k2 hL (y 1), poisson_psi_even k3 hL (y 2)]
  have hscale : ((1 / L : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) * ((1 / L : ℝ) : ℂ)) = ((1 / L ^ 3 : ℝ) : ℂ) := by
    push_cast; ring
  calc ((1 / L : ℝ) : ℂ) * (∑' m1 : ℤ, (-1 : ℂ) ^ k1 * psi (2 * k1) (m1 / L) *
          Complex.exp (2 * Real.pi * I * (m1 : ℂ) * (y 0 : ℂ) / (L : ℂ))) *
        (((1 / L : ℝ) : ℂ) * (∑' m2 : ℤ, (-1 : ℂ) ^ k2 * psi (2 * k2) (m2 / L) *
          Complex.exp (2 * Real.pi * I * (m2 : ℂ) * (y 1 : ℂ) / (L : ℂ))) *
         (((1 / L : ℝ) : ℂ) * (∑' m3 : ℤ, (-1 : ℂ) ^ k3 * psi (2 * k3) (m3 / L) *
          Complex.exp (2 * Real.pi * I * (m3 : ℂ) * (y 2 : ℂ) / (L : ℂ)))))
      = (((1 / L : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) * ((1 / L : ℝ) : ℂ))) *
        ((∑' m1 : ℤ, (-1 : ℂ) ^ k1 * psi (2 * k1) (m1 / L) *
          Complex.exp (2 * Real.pi * I * (m1 : ℂ) * (y 0 : ℂ) / (L : ℂ))) *
         ((∑' m2 : ℤ, (-1 : ℂ) ^ k2 * psi (2 * k2) (m2 / L) *
          Complex.exp (2 * Real.pi * I * (m2 : ℂ) * (y 1 : ℂ) / (L : ℂ))) *
          (∑' m3 : ℤ, (-1 : ℂ) ^ k3 * psi (2 * k3) (m3 / L) *
          Complex.exp (2 * Real.pi * I * (m3 : ℂ) * (y 2 : ℂ) / (L : ℂ))))) := by ring
    _ = ((1 / L ^ 3 : ℝ) : ℂ) * _ := by rw [hscale]
    _ = ((1 / L ^ 3 : ℝ) : ℂ) * ∑' m : ℤ × ℤ × ℤ,
          ((-1 : ℂ) ^ (k1 + k2 + k3) *
            (psi (2 * k1) (m.1 / L) * psi (2 * k2) (m.2.1 / L) * psi (2 * k3) (m.2.2 / L))) *
            Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ)) := by
      congr 1
      rw [tsum_mul_tsum_of_summable_norm hd2 hd3, tsum_mul_tsum_of_summable_norm hd1 hd23_norm]
      congr 1; ext ⟨m1, m2, m3⟩
      rw [pow_add, pow_add]
      have hexp :
          Complex.exp (2 * ↑Real.pi * I * ↑m1 * ↑(y 0) / ↑L) *
          (Complex.exp (2 * ↑Real.pi * I * ↑m2 * ↑(y 1) / ↑L) *
           Complex.exp (2 * ↑Real.pi * I * ↑m3 * ↑(y 2) / ↑L)) =
          Complex.exp (2 * ↑Real.pi * I * (↑m1 * ↑(y 0) + ↑m2 * ↑(y 1) + ↑m3 * ↑(y 2)) / ↑L) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      calc (-1 : ℂ) ^ k1 * psi (2 * k1) (m1 / L) * Complex.exp (2 * ↑Real.pi * I * ↑m1 * ↑(y 0) / ↑L) *
            ((-1 : ℂ) ^ k2 * psi (2 * k2) (m2 / L) * Complex.exp (2 * ↑Real.pi * I * ↑m2 * ↑(y 1) / ↑L) *
             ((-1 : ℂ) ^ k3 * psi (2 * k3) (m3 / L) * Complex.exp (2 * ↑Real.pi * I * ↑m3 * ↑(y 2) / ↑L)))
          = ((-1 : ℂ) ^ k1 * (-1 : ℂ) ^ k2 * (-1 : ℂ) ^ k3 *
             (psi (2 * k1) (m1 / L) * psi (2 * k2) (m2 / L) * psi (2 * k3) (m3 / L))) *
            (Complex.exp (2 * ↑Real.pi * I * ↑m1 * ↑(y 0) / ↑L) *
             (Complex.exp (2 * ↑Real.pi * I * ↑m2 * ↑(y 1) / ↑L) *
              Complex.exp (2 * ↑Real.pi * I * ↑m3 * ↑(y 2) / ↑L))) := by ring
        _ = _ := by rw [hexp]

/-- A finite 3D separable even-Hermite witness and its Fourier dual. -/
noncomputable def evalHerm3D (terms : List (ℝ × ℕ × ℕ × ℕ)) (x : Fin 3 → ℝ) : ℝ :=
  (terms.map fun t => t.1 * (psiR (2 * t.2.1) (x 0) * psiR (2 * t.2.2.1) (x 1) * psiR (2 * t.2.2.2) (x 2))).sum

noncomputable def evalHerm3DHat (terms : List (ℝ × ℕ × ℕ × ℕ)) (u : Fin 3 → ℝ) : ℝ :=
  (terms.map fun t =>
    t.1 * ((-1 : ℝ) ^ (t.2.1 + t.2.2.1 + t.2.2.2) *
      (psiR (2 * t.2.1) (u 0) * psiR (2 * t.2.2.1) (u 1) * psiR (2 * t.2.2.2) (u 2)))).sum

lemma summable_evalHerm3D_shift_real (terms : List (ℝ × ℕ × ℕ × ℕ)) {L : ℝ} (hL : 0 < L) (y : Fin 3 → ℝ) :
    Summable (fun n : ℤ × ℤ × ℤ => evalHerm3D terms (fun i => y i + L * intVec n i)) := by
  induction terms with
  | nil => simp [evalHerm3D, summable_zero]
  | cons hd tl ih =>
    rcases hd with ⟨c, k1, k2, k3⟩
    have hs1 := summable_norm_psi_shift (2 * k1) hL (y 0)
    have hs2 := summable_norm_psi_shift (2 * k2) hL (y 1)
    have hs3 := summable_norm_psi_shift (2 * k3) hL (y 2)
    have hs23 : Summable (fun p : ℤ × ℤ => ‖psi (2 * k2) (y 1 + L * p.1) * psi (2 * k3) (y 2 + L * p.2)‖) := by
      refine (summable_mul_of_summable_norm hs2.norm hs3.norm).congr fun p => by simp
    have hprodC : Summable (fun n : ℤ × ℤ × ℤ =>
        ((c : ℂ) * (psi (2 * k1) (y 0 + L * n.1) * psi (2 * k2) (y 1 + L * n.2.1) * psi (2 * k3) (y 2 + L * n.2.2)))) := by
      have h123 := summable_mul_of_summable_norm hs1 hs23
      exact (h123.congr fun n => by ring).mul_left (c : ℂ)
    have hprodR : Summable (fun n : ℤ × ℤ × ℤ =>
        c * (psiR (2 * k1) (y 0 + L * n.1) * psiR (2 * k2) (y 1 + L * n.2.1) * psiR (2 * k3) (y 2 + L * n.2.2))) := by
      have := Complex.reCLM.summable hprodC
      refine this.congr fun n => ?_
      simp [psi_eq_ofReal_psiR]
    have hstep : (fun n : ℤ × ℤ × ℤ => evalHerm3D ((c, k1, k2, k3) :: tl) (fun i => y i + L * intVec n i)) =
        fun n =>
          c * (psiR (2 * k1) (y 0 + L * n.1) * psiR (2 * k2) (y 1 + L * n.2.1) * psiR (2 * k3) (y 2 + L * n.2.2)) +
          evalHerm3D tl (fun i => y i + L * intVec n i) := by
      ext n; simp [evalHerm3D]
    rw [hstep]
    exact hprodR.add ih

lemma summable_evalHerm3D_shift (terms : List (ℝ × ℕ × ℕ × ℕ)) {L : ℝ} (hL : 0 < L) (y : Fin 3 → ℝ) :
    Summable (fun n : ℤ × ℤ × ℤ => (evalHerm3D terms (fun i => y i + L * intVec n i) : ℂ)) :=
  Complex.ofRealCLM.summable (summable_evalHerm3D_shift_real terms hL y)

lemma summable_evalHerm3DHat_dual (terms : List (ℝ × ℕ × ℕ × ℕ)) {L : ℝ} (hL : 0 < L) (y : Fin 3 → ℝ) :
    Summable (fun m : ℤ × ℤ × ℤ =>
      (evalHerm3DHat terms (fun i => intVec m i / L) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ))) := by
  induction terms with
  | nil => simp [evalHerm3DHat, summable_zero]
  | cons hd tl ih =>
    rcases hd with ⟨c, k1, k2, k3⟩
    have hd1 := summable_norm_psi_dual k1 hL (y 0)
    have hd2 := summable_norm_psi_dual k2 hL (y 1)
    have hd3 := summable_norm_psi_dual k3 hL (y 2)
    have hd23 : Summable (fun p : ℤ × ℤ =>
        ‖((-1 : ℂ) ^ k2 * psi (2 * k2) (p.1 / L) * Complex.exp (2 * Real.pi * I * (p.1 : ℂ) * (y 1 : ℂ) / (L : ℂ))) *
         ((-1 : ℂ) ^ k3 * psi (2 * k3) (p.2 / L) * Complex.exp (2 * Real.pi * I * (p.2 : ℂ) * (y 2 : ℂ) / (L : ℂ)))‖) := by
      refine (summable_mul_of_summable_norm hd2.norm hd3.norm).congr fun p => by simp
    have hprod : Summable (fun m : ℤ × ℤ × ℤ =>
        ((c : ℂ) * ((-1 : ℂ) ^ (k1 + k2 + k3) *
          (psi (2 * k1) (m.1 / L) * psi (2 * k2) (m.2.1 / L) * psi (2 * k3) (m.2.2 / L)))) *
        Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ))) := by
      have h123 := (summable_mul_of_summable_norm hd1 hd23).mul_left (c : ℂ)
      refine h123.congr fun ⟨m1, m2, m3⟩ => ?_
      rw [pow_add, pow_add]
      have hexp :
          Complex.exp (2 * ↑Real.pi * I * ↑m1 * ↑(y 0) / ↑L) *
          (Complex.exp (2 * ↑Real.pi * I * ↑m2 * ↑(y 1) / ↑L) *
           Complex.exp (2 * ↑Real.pi * I * ↑m3 * ↑(y 2) / ↑L)) =
          Complex.exp (2 * ↑Real.pi * I * (↑m1 * ↑(y 0) + ↑m2 * ↑(y 1) + ↑m3 * ↑(y 2)) / ↑L) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      calc (c : ℂ) * ((-1 : ℂ) ^ k1 * psi (2 * k1) (m1 / L) * Complex.exp (2 * ↑Real.pi * I * ↑m1 * ↑(y 0) / ↑L) *
            ((-1 : ℂ) ^ k2 * psi (2 * k2) (m2 / L) * Complex.exp (2 * ↑Real.pi * I * ↑m2 * ↑(y 1) / ↑L) *
             ((-1 : ℂ) ^ k3 * psi (2 * k3) (m3 / L) * Complex.exp (2 * ↑Real.pi * I * ↑m3 * ↑(y 2) / ↑L))))
          = (c : ℂ) * ((-1 : ℂ) ^ k1 * (-1 : ℂ) ^ k2 * (-1 : ℂ) ^ k3 *
             (psi (2 * k1) (m1 / L) * psi (2 * k2) (m2 / L) * psi (2 * k3) (m3 / L))) *
            (Complex.exp (2 * ↑Real.pi * I * ↑m1 * ↑(y 0) / ↑L) *
             (Complex.exp (2 * ↑Real.pi * I * ↑m2 * ↑(y 1) / ↑L) *
              Complex.exp (2 * ↑Real.pi * I * ↑m3 * ↑(y 2) / ↑L))) := by ring
        _ = _ := by rw [hexp]
    have hstep : (fun m : ℤ × ℤ × ℤ =>
        (evalHerm3DHat ((c, k1, k2, k3) :: tl) (fun i => intVec m i / L) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ))) =
        fun m : ℤ × ℤ × ℤ =>
          ((c : ℂ) * ((-1 : ℂ) ^ (k1 + k2 + k3) *
            (psi (2 * k1) (m.1 / L) * psi (2 * k2) (m.2.1 / L) * psi (2 * k3) (m.2.2 / L)))) *
          Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ)) +
          (evalHerm3DHat tl (fun i => intVec m i / L) : ℂ) *
          Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ)) := by
      ext m; simp [evalHerm3DHat, psi_eq_ofReal_psiR, add_mul]
    rw [hstep]
    exact hprod.add ih

/-- Full 3D Poisson summation for any finite even-Hermite witness on Lℤ^3! -/
theorem poisson_3d (terms : List (ℝ × ℕ × ℕ × ℕ)) {L : ℝ} (hL : 0 < L) (y : Fin 3 → ℝ) :
    ∑' n : ℤ × ℤ × ℤ, (evalHerm3D terms (fun i => y i + L * intVec n i) : ℂ) =
    ((1 / L ^ 3 : ℝ) : ℂ) * ∑' m : ℤ × ℤ × ℤ,
      (evalHerm3DHat terms (fun i => intVec m i / L) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ)) := by
  induction terms with
  | nil => simp [evalHerm3D, evalHerm3DHat]
  | cons hd tl ih =>
    rcases hd with ⟨c, k1, k2, k3⟩
    have hL1 := summable_evalHerm3D_shift [(c, k1, k2, k3)] hL y
    have hL2 := summable_evalHerm3D_shift tl hL y
    have hR1 := summable_evalHerm3DHat_dual [(c, k1, k2, k3)] hL y
    have hR2 := summable_evalHerm3DHat_dual tl hL y
    have hsplitL : (fun n : ℤ × ℤ × ℤ =>
        (evalHerm3D ((c, k1, k2, k3) :: tl) (fun i => y i + L * intVec n i) : ℂ)) =
        fun n =>
          (evalHerm3D [(c, k1, k2, k3)] (fun i => y i + L * intVec n i) : ℂ) +
          (evalHerm3D tl (fun i => y i + L * intVec n i) : ℂ) := by
      ext n; simp [evalHerm3D]
    have hsplitR : (fun m : ℤ × ℤ × ℤ =>
        (evalHerm3DHat ((c, k1, k2, k3) :: tl) (fun i => intVec m i / L) : ℂ) *
          Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ))) =
        fun m =>
          (evalHerm3DHat [(c, k1, k2, k3)] (fun i => intVec m i / L) : ℂ) *
            Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ)) +
          (evalHerm3DHat tl (fun i => intVec m i / L) : ℂ) *
            Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ)) := by
      ext m; simp [evalHerm3DHat, add_mul]
    rw [hsplitL, hsplitR, hL1.tsum_add hL2, hR1.tsum_add hR2, mul_add, ih]
    congr 1
    have hsingle : ∑' n : ℤ × ℤ × ℤ,
        (evalHerm3D [(c, k1, k2, k3)] (fun i => y i + L * intVec n i) : ℂ) =
        (c : ℂ) * ∑' n : ℤ × ℤ × ℤ,
          psi (2 * k1) (y 0 + L * n.1) * psi (2 * k2) (y 1 + L * n.2.1) * psi (2 * k3) (y 2 + L * n.2.2) := by
      rw [← tsum_mul_left]; congr 1; ext n; simp [evalHerm3D, psi_eq_ofReal_psiR]
    have hsingleR : ∑' m : ℤ × ℤ × ℤ,
        (evalHerm3DHat [(c, k1, k2, k3)] (fun i => intVec m i / L) : ℂ) *
          Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ)) =
        (c : ℂ) * ∑' m : ℤ × ℤ × ℤ,
          ((-1 : ℂ) ^ (k1 + k2 + k3) *
            (psi (2 * k1) (m.1 / L) * psi (2 * k2) (m.2.1 / L) * psi (2 * k3) (m.2.2 / L))) *
            Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2) / (L : ℂ)) := by
      rw [← tsum_mul_left]; congr 1; ext m; simp [evalHerm3DHat, psi_eq_ofReal_psiR]; ring
    rw [hsingle, hsingleR, poisson_3d_term k1 k2 k3 hL y]
    ring

/-- MAIN 3D COHN–ELKIES CUBE PACKING BOUND (ZERO SORRY!):
    For any finite center set A in ℝ^3 and period L > 0 whose periodic differences (a - b + L*n)
    satisfy f(a - b + L*n) ≤ 0 whenever (a, n) ≠ (b, 0), with f̂ ≥ 0 everywhere and f(0) ≥ 0:
      |A| * f̂(0) ≤ L^3 * f(0). -/
theorem cohn_elkies_cube
    (terms : List (ℝ × ℕ × ℕ × ℕ)) {L : ℝ} (hL : 0 < L)
    (A : Finset (Fin 3 → ℝ))
    (hnonpos : ∀ a ∈ A, ∀ b ∈ A, ∀ n : ℤ × ℤ × ℤ,
      (a ≠ b ∨ n ≠ (0, 0, 0)) →
      evalHerm3D terms (fun i => (a i - b i) + L * intVec n i) ≤ 0)
    (hhat_nonneg : ∀ u : Fin 3 → ℝ, 0 ≤ evalHerm3DHat terms u)
    (hf0_nonneg : 0 ≤ evalHerm3D terms 0) :
    (A.card : ℝ) * evalHerm3DHat terms 0 ≤ L ^ 3 * evalHerm3D terms 0 := by
  by_cases hA : A.card = 0
  · simp only [hA, Nat.cast_zero, zero_mul]; positivity
  let phase (m : ℤ × ℤ × ℤ) (a : Fin 3 → ℝ) : ℂ :=
    Complex.exp (2 * Real.pi * I * ((m.1 : ℂ) * a 0 + (m.2.1 : ℂ) * a 1 + (m.2.2 : ℂ) * a 2) / (L : ℂ))
  let charSum (m : ℤ × ℤ × ℤ) : ℂ := ∑ a ∈ A, phase m a
  have hphase_diff : ∀ m a b,
      Complex.exp (2 * Real.pi * I *
        ((m.1 : ℂ) * (a 0 - b 0) + (m.2.1 : ℂ) * (a 1 - b 1) + (m.2.2 : ℂ) * (a 2 - b 2)) / (L : ℂ)) =
      phase m a * (starRingEnd ℂ) (phase m b) := by
    intro m a b
    dsimp [phase]
    rw [← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * I * (↑m.1 * ↑(b 0) + ↑m.2.1 * ↑(b 1) + ↑m.2.2 * ↑(b 2)) / ↑L) =
        -(2 * ↑Real.pi * I * (↑m.1 * ↑(b 0) + ↑m.2.1 * ↑(b 1) + ↑m.2.2 * ↑(b 2)) / ↑L) := by
      simp [map_div₀, map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, ← Complex.exp_add]
    congr 1; ring
  have hchar : ∀ m : ℤ × ℤ × ℤ,
      (∑ a ∈ A, ∑ b ∈ A,
        Complex.exp (2 * Real.pi * I *
          ((m.1 : ℂ) * (a 0 - b 0) + (m.2.1 : ℂ) * (a 1 - b 1) + (m.2.2 : ℂ) * (a 2 - b 2)) / (L : ℂ))) =
      ((Complex.normSq (charSum m) : ℝ) : ℂ) := by
    intro m
    calc (∑ a ∈ A, ∑ b ∈ A,
            Complex.exp (2 * Real.pi * I *
              ((m.1 : ℂ) * (a 0 - b 0) + (m.2.1 : ℂ) * (a 1 - b 1) + (m.2.2 : ℂ) * (a 2 - b 2)) / (L : ℂ)))
        = ∑ a ∈ A, ∑ b ∈ A, (phase m a * (starRingEnd ℂ) (phase m b)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hphase_diff m a b
      _ = (∑ a ∈ A, phase m a) * (∑ b ∈ A, (starRingEnd ℂ) (phase m b)) := by
            rw [Finset.sum_mul_sum]
      _ = charSum m * (starRingEnd ℂ) (charSum m) := by
            simp [charSum, map_sum]
      _ = ((Complex.normSq (charSum m) : ℝ) : ℂ) := Complex.mul_conj (charSum m)
  -- Real-part Poisson identity summed over A × A:
  have hdual_summable_C : Summable (fun m : ℤ × ℤ × ℤ =>
      ∑ a ∈ A, ∑ b ∈ A,
        (evalHerm3DHat terms (fun i => intVec m i / L) : ℂ) *
          Complex.exp (2 * Real.pi * I *
            ((m.1 : ℂ) * (a 0 - b 0) + (m.2.1 : ℂ) * (a 1 - b 1) + (m.2.2 : ℂ) * (a 2 - b 2)) / (L : ℂ))) := by
    refine summable_sum fun a _ => summable_sum fun b _ => ?_
    simpa using summable_evalHerm3DHat_dual terms hL (fun i => a i - b i)
  have hdual_summable : Summable (fun m : ℤ × ℤ × ℤ =>
      evalHerm3DHat terms (fun i => intVec m i / L) * Complex.normSq (charSum m)) := by
    have hR := Complex.reCLM.summable hdual_summable_C
    refine hR.congr fun m => ?_
    have heq : (∑ a ∈ A, ∑ b ∈ A,
        (evalHerm3DHat terms (fun i => intVec m i / L) : ℂ) *
          Complex.exp (2 * Real.pi * I *
            ((m.1 : ℂ) * (a 0 - b 0) + (m.2.1 : ℂ) * (a 1 - b 1) + (m.2.2 : ℂ) * (a 2 - b 2)) / (L : ℂ))) =
        ((evalHerm3DHat terms (fun i => intVec m i / L) * Complex.normSq (charSum m) : ℝ) : ℂ) := by
      simp_rw [← Finset.mul_sum, hchar m]; push_cast; rfl
    change (∑ a ∈ A, ∑ b ∈ A,
        (evalHerm3DHat terms (fun i => intVec m i / L) : ℂ) *
          Complex.exp (2 * Real.pi * I *
            ((m.1 : ℂ) * (a 0 - b 0) + (m.2.1 : ℂ) * (a 1 - b 1) + (m.2.2 : ℂ) * (a 2 - b 2)) / (L : ℂ))).re = _
    rw [heq, Complex.ofReal_re]
  have hsum_real :
      (∑ a ∈ A, ∑ b ∈ A, ∑' n : ℤ × ℤ × ℤ, evalHerm3D terms (fun i => (a i - b i) + L * intVec n i)) =
      (1 / L ^ 3) * ∑' m : ℤ × ℤ × ℤ,
        evalHerm3DHat terms (fun i => intVec m i / L) * Complex.normSq (charSum m) := by
    have hC :
        (∑ a ∈ A, ∑ b ∈ A, ∑' n : ℤ × ℤ × ℤ, (evalHerm3D terms (fun i => (a i - b i) + L * intVec n i) : ℂ)) =
        ((1 / L ^ 3 : ℝ) : ℂ) * ∑' m : ℤ × ℤ × ℤ,
          ((evalHerm3DHat terms (fun i => intVec m i / L) * Complex.normSq (charSum m) : ℝ) : ℂ) := by
      have h1 : ∀ a ∈ A, ∀ b ∈ A,
          (∑' n : ℤ × ℤ × ℤ, (evalHerm3D terms (fun i => (a i - b i) + L * intVec n i) : ℂ)) =
          ((1 / L ^ 3 : ℝ) : ℂ) * ∑' m : ℤ × ℤ × ℤ,
            (evalHerm3DHat terms (fun i => intVec m i / L) : ℂ) *
              Complex.exp (2 * Real.pi * I *
                ((m.1 : ℂ) * (a 0 - b 0) + (m.2.1 : ℂ) * (a 1 - b 1) + (m.2.2 : ℂ) * (a 2 - b 2)) / (L : ℂ)) :=
        fun a _ b _ => by simpa using poisson_3d terms hL (fun i => a i - b i)
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb]
      simp_rw [← Finset.mul_sum]
      congr 1
      let term (a b : Fin 3 → ℝ) (m : ℤ × ℤ × ℤ) : ℂ :=
        (evalHerm3DHat terms (fun i => intVec m i / L) : ℂ) *
          Complex.exp (2 * Real.pi * I *
            ((m.1 : ℂ) * (a 0 - b 0) + (m.2.1 : ℂ) * (a 1 - b 1) + (m.2.2 : ℂ) * (a 2 - b 2)) / (L : ℂ))
      have hterm_s : ∀ a b, Summable (term a b) :=
        fun a b => by simpa [term] using summable_evalHerm3DHat_dual terms hL (fun i => a i - b i)
      have hswap1 : ∀ a ∈ A, (∑ b ∈ A, ∑' m, term a b m) = ∑' m, ∑ b ∈ A, term a b m :=
        fun a _ => (Summable.tsum_finsetSum (f := fun b m => term a b m) (fun b _ => hterm_s a b)).symm
      have hswap2 : (∑ a ∈ A, ∑' m, ∑ b ∈ A, term a b m) = ∑' m, ∑ a ∈ A, ∑ b ∈ A, term a b m :=
        (Summable.tsum_finsetSum (f := fun a m => ∑ b ∈ A, term a b m)
          (fun a _ => summable_sum (fun b _ => hterm_s a b))).symm
      change (∑ a ∈ A, ∑ b ∈ A, ∑' m, term a b m) = _
      rw [Finset.sum_congr rfl hswap1, hswap2]
      congr 1; ext m
      dsimp [term]
      simp_rw [← Finset.mul_sum, hchar m]
      push_cast; rfl
    have hre := congr_arg Complex.re hC
    have hLHS_re :
        (∑ a ∈ A, ∑ b ∈ A, ∑' n : ℤ × ℤ × ℤ, (evalHerm3D terms (fun i => (a i - b i) + L * intVec n i) : ℂ)).re =
        ∑ a ∈ A, ∑ b ∈ A, ∑' n : ℤ × ℤ × ℤ, evalHerm3D terms (fun i => (a i - b i) + L * intVec n i) := by
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum (summable_evalHerm3D_shift terms hL (fun i => a i - b i))]
      simp
    have hRHS_re :
        (((1 / L ^ 3 : ℝ) : ℂ) * ∑' m : ℤ × ℤ × ℤ,
          ((evalHerm3DHat terms (fun i => intVec m i / L) * Complex.normSq (charSum m) : ℝ) : ℂ)).re =
        (1 / L ^ 3) * ∑' m : ℤ × ℤ × ℤ,
          evalHerm3DHat terms (fun i => intVec m i / L) * Complex.normSq (charSum m) := by
      rw [Complex.re_ofReal_mul]
      congr 1
      have hsC : Summable (fun m : ℤ × ℤ × ℤ => ((evalHerm3DHat terms (fun i => intVec m i / L) * Complex.normSq (charSum m) : ℝ) : ℂ)) := Complex.ofRealCLM.summable hdual_summable
      rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsC]
      simp
    linarith
  -- Upper bound LHS by |A| * f(0):
  have hLHS_le :
      (∑ a ∈ A, ∑ b ∈ A, ∑' n : ℤ × ℤ × ℤ, evalHerm3D terms (fun i => (a i - b i) + L * intVec n i)) ≤
      (A.card : ℝ) * evalHerm3D terms 0 := by
    have hterm : ∀ a ∈ A, ∀ b ∈ A,
        (∑' n : ℤ × ℤ × ℤ, evalHerm3D terms (fun i => (a i - b i) + L * intVec n i)) ≤
        if a = b then evalHerm3D terms 0 else 0 := by
      intro a ha b hb
      have hsr := summable_evalHerm3D_shift_real terms hL (fun i => a i - b i)
      let f_ab (n : ℤ × ℤ × ℤ) : ℝ := evalHerm3D terms (fun i => (a i - b i) + L * intVec n i)
      have hsr' : Summable f_ab := hsr
      change ∑' n, f_ab n ≤ _
      split_ifs with hab
      · subst hab
        let g0 (n : ℤ × ℤ × ℤ) : ℝ := if n = (0, 0, 0) then evalHerm3D terms 0 else 0
        have hle_single : ∀ n : ℤ × ℤ × ℤ, f_ab n ≤ g0 n := by
          intro n; dsimp [f_ab, g0]
          split_ifs with hn
          · subst hn
            have hz : (fun i : Fin 3 => (a i - a i) + L * intVec (0, 0, 0) i) = 0 := by
              ext i; fin_cases i <;> simp
            rw [hz]
          · exact hnonpos a ha a ha n (Or.inr hn)
        have hsum_single : Summable g0 :=
          summable_of_ne_finset_zero (s := {(0, 0, 0)}) fun n hn => by
            dsimp [g0]; rw [ite_eq_right_iff]; intro h; exact absurd (by simpa using h) hn
        have hg0_sum : ∑' n, g0 n = evalHerm3D terms 0 := by
          rw [tsum_eq_single (0, 0, 0)]
          · simp [g0]
          · intro n hn; simp [g0, hn]
        exact (hsr'.tsum_le_tsum hle_single hsum_single).trans_eq hg0_sum
      · exact (hsr'.tsum_le_tsum (fun n => hnonpos a ha b hb n (Or.inl hab)) summable_zero).trans_eq tsum_zero
    calc (∑ a ∈ A, ∑ b ∈ A, ∑' n : ℤ × ℤ × ℤ, evalHerm3D terms (fun i => (a i - b i) + L * intVec n i))
        ≤ ∑ a ∈ A, ∑ b ∈ A, (if a = b then evalHerm3D terms 0 else 0) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
      _ = ∑ a ∈ A, evalHerm3D terms 0 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          simp [ha]
      _ = (A.card : ℝ) * evalHerm3D terms 0 := by simp
  -- Lower bound RHS by (1/L^3) * fHat(0) * |A|^2:
  have hRHS_ge :
      (1 / L ^ 3) * (evalHerm3DHat terms 0 * (A.card : ℝ) ^ 2) ≤
      (1 / L ^ 3) * ∑' m : ℤ × ℤ × ℤ,
        evalHerm3DHat terms (fun i => intVec m i / L) * Complex.normSq (charSum m) := by
    have hnonneg : ∀ m : ℤ × ℤ × ℤ,
        0 ≤ evalHerm3DHat terms (fun i => intVec m i / L) * Complex.normSq (charSum m) :=
      fun m => mul_nonneg (hhat_nonneg _) (Complex.normSq_nonneg _)
    have h0 := hdual_summable.le_tsum (0, 0, 0) (fun m _ => hnonneg m)
    have hzero_vec : (fun i : Fin 3 => intVec (0, 0, 0) i / L) = 0 := by
      ext i; fin_cases i <;> simp
    have hchar0 : Complex.normSq (charSum (0, 0, 0)) = (A.card : ℝ) ^ 2 := by
      have hc : charSum (0, 0, 0) = (A.card : ℂ) := by
        simp [charSum, phase]
      rw [hc, Complex.normSq_natCast]
      ring
    rw [hzero_vec, hchar0] at h0
    have hL3 : 0 ≤ 1 / L ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_left h0 hL3
  -- Combine & cancel |A| > 0!
  have hcomb : (1 / L ^ 3) * (evalHerm3DHat terms 0 * (A.card : ℝ) ^ 2) ≤ (A.card : ℝ) * evalHerm3D terms 0 := by
    linarith
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)
  have hL3pos : (0 : ℝ) < L ^ 3 := pow_pos hL 3
  have hmul := mul_le_mul_of_nonneg_left hcomb hL3pos.le
  have hsimp : L ^ 3 * ((1 / L ^ 3) * (evalHerm3DHat terms 0 * (A.card : ℝ) ^ 2)) =
      (A.card : ℝ) * ((A.card : ℝ) * evalHerm3DHat terms 0) := by
    field_simp [ne_of_gt hL3pos]
  rw [hsimp] at hmul
  have hmul2 : (A.card : ℝ) * ((A.card : ℝ) * evalHerm3DHat terms 0) ≤ (A.card : ℝ) * (L ^ 3 * evalHerm3D terms 0) := by
    linarith
  exact le_of_mul_le_mul_left hmul2 hApos


end Octahedron
