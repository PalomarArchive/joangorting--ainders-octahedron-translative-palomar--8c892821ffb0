/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Octahedron.Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Cube-to-Ball Cohn–Elkies Upper Bound for Arbitrary Translative Packings of `Oct`

Proves `deltaT_le_of_witness`: for any finite separable even-Hermite witness `terms` satisfying
`f̂ ≥ 0`, `f̂(0) > 0`, `f(0) ≥ 0`, and `f(x) ≤ 0` outside the open octahedron in `z = √π x`
coordinates (`∑ |z_i| < 31/10`), we have:
  `deltaT ≤ ENNReal.ofReal ((29791 / 6000) / (π * √π) * (f(0) / f̂(0)))`.
-/

@[expose] public section

namespace Octahedron

open Real MeasureTheory Filter
open scoped ENNReal Pointwise BigOperators

/-- Finite-subset cardinality bound inside any axis-aligned cube of half-side `s > 0`. -/
lemma packing_cube_finset_card_le
    (terms : List (ℝ × ℕ × ℕ × ℕ))
    (hhat_nn : ∀ u : Fin 3 → ℝ, 0 ≤ evalHerm3DHat terms u)
    (hhat_pos : 0 < evalHerm3DHat terms 0)
    (hf0_nn : 0 ≤ evalHerm3D terms 0)
    (hext : ∀ x : Fin 3 → ℝ,
      31 / 10 ≤ |Real.sqrt Real.pi * x 0| + |Real.sqrt Real.pi * x 1| + |Real.sqrt Real.pi * x 2| →
      evalHerm3D terms x ≤ 0)
    {X : Set E} (hX : Packing X) (c : E) {s : ℝ} (hs : 0 < s)
    (F : Finset E) (hFX : (F : Set E) ⊆ X)
    (hFcube : ∀ x ∈ F, ∀ i : Fin 3, |x i - c i| ≤ s) :
    (F.card : ℝ) ≤
      ((31 / 20 : ℝ) ^ 3 / (Real.pi * Real.sqrt Real.pi) *
        (evalHerm3D terms 0 / evalHerm3DHat terms 0)) * (2 * s + 2) ^ 3 := by
  let α : ℝ := 31 / (20 * Real.sqrt Real.pi)
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let L : ℝ := α * (2 * s + 2)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let φ : E → (Fin 3 → ℝ) := fun x i => α * (x i - c i)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    ext i
    have hi : α * (x i - c i) = α * (y i - c i) := congr_fun hxy i
    have hsub := mul_left_cancel₀ (ne_of_gt hα_pos) hi
    linarith
  let A : Finset (Fin 3 → ℝ) := F.image φ
  have hcard : A.card = F.card := Finset.card_image_of_injective F hφ_inj
  have hnonpos : ∀ a ∈ A, ∀ b ∈ A, ∀ n : ℤ × ℤ × ℤ,
      (a ≠ b ∨ n ≠ (0, 0, 0)) →
      evalHerm3D terms (fun i => (a i - b i) + L * intVec n i) ≤ 0 := by
    intro a ha b hb n hne
    rcases Finset.mem_image.mp ha with ⟨x, hxF, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hyF, rfl⟩
    apply hext
    have hmul_sqrt : Real.sqrt Real.pi * α = 31 / 20 := by
      dsimp [α]; field_simp [ne_of_gt hsqrt_pos]
    have hcoord : ∀ i : Fin 3,
        Real.sqrt Real.pi * ((φ x i - φ y i) + L * intVec n i) =
        (31 / 20 : ℝ) * ((x i - y i) + (2 * s + 2) * intVec n i) := by
      intro i
      dsimp [φ, L]
      calc Real.sqrt Real.pi * ((α * (x i - c i) - α * (y i - c i)) + α * (2 * s + 2) * intVec n i)
          = (Real.sqrt Real.pi * α) * ((x i - y i) + (2 * s + 2) * intVec n i) := by ring
        _ = (31 / 20 : ℝ) * ((x i - y i) + (2 * s + 2) * intVec n i) := by rw [hmul_sqrt]
    by_cases hn0 : n = (0, 0, 0)
    · subst hn0
      have hxy : x ≠ y := by
        intro heq; subst heq
        rcases hne with h | h
        · exact h rfl
        · exact h rfl
      have hdisj : Disjoint ((x + ·) '' interior Oct) ((y + ·) '' interior Oct) :=
        hX (hFX hxF) (hFX hyF) hxy
      have hsep := oct_diff_exterior hdisj
      have h3120 : |(31 / 20 : ℝ)| = 31 / 20 := abs_of_pos (by norm_num)
      have hc0 : |Real.sqrt Real.pi * ((φ x 0 - φ y 0) + L * intVec (0, 0, 0) 0)| = (31 / 20 : ℝ) * |x 0 - y 0| := by
        rw [hcoord 0, intVec_0, Int.cast_zero, mul_zero, add_zero, abs_mul, h3120]
      have hc1 : |Real.sqrt Real.pi * ((φ x 1 - φ y 1) + L * intVec (0, 0, 0) 1)| = (31 / 20 : ℝ) * |x 1 - y 1| := by
        rw [hcoord 1, intVec_1, Int.cast_zero, mul_zero, add_zero, abs_mul, h3120]
      have hc2 : |Real.sqrt Real.pi * ((φ x 2 - φ y 2) + L * intVec (0, 0, 0) 2)| = (31 / 20 : ℝ) * |x 2 - y 2| := by
        rw [hcoord 2, intVec_2, Int.cast_zero, mul_zero, add_zero, abs_mul, h3120]
      rw [hc0, hc1, hc2]
      linarith
    · -- Some coordinate of n is nonzero, so |intVec n i| ≥ 1!
      have hex_i : ∃ i : Fin 3, (1 : ℝ) ≤ |intVec n i| := by
        rcases n with ⟨n0, n1, n2⟩
        by_cases h0 : n0 ≠ 0
        · refine ⟨0, ?_⟩
          have : (1 : ℤ) ≤ |n0| := Int.one_le_abs h0
          dsimp only [intVec]; exact_mod_cast this
        · push Not at h0
          by_cases h1 : n1 ≠ 0
          · refine ⟨1, ?_⟩
            have : (1 : ℤ) ≤ |n1| := Int.one_le_abs h1
            dsimp only [intVec]; exact_mod_cast this
          · push Not at h1
            have h2 : n2 ≠ 0 := by
              intro h2; exact hn0 (by simp [h0, h1, h2])
            refine ⟨2, ?_⟩
            have : (1 : ℤ) ≤ |n2| := Int.one_le_abs h2
            dsimp only [intVec]; exact_mod_cast this
      rcases hex_i with ⟨i, hi⟩
      have hdiff_le : |x i - y i| ≤ 2 * s := by
        have hx := hFcube x hxF i
        have hy := hFcube y hyF i
        have htri : |x i - y i| ≤ |x i - c i| + |y i - c i| := by
          have : x i - y i = (x i - c i) - (y i - c i) := by ring
          rw [this]; exact abs_sub _ _
        linarith
      have hshift_ge : 2 ≤ |(x i - y i) + (2 * s + 2) * intVec n i| := by
        have h1 : |(2 * s + 2) * intVec n i| - |x i - y i| ≤ |(x i - y i) + (2 * s + 2) * intVec n i| := by
          have := abs_sub_abs_le_abs_sub ((2 * s + 2) * intVec n i) (-(x i - y i))
          rw [abs_neg, sub_neg_eq_add] at this
          rwa [add_comm ((2 * s + 2) * intVec n i) (x i - y i)] at this
        have h2 : 2 * s + 2 ≤ |(2 * s + 2) * intVec n i| := by
          rw [abs_mul, abs_of_pos (by linarith)]
          nlinarith
        linarith
      have hscaled : 31 / 10 ≤ |Real.sqrt Real.pi * ((φ x i - φ y i) + L * intVec n i)| := by
        rw [hcoord i, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 31 / 20)]
        linarith
      have hnn0 : 0 ≤ |Real.sqrt Real.pi * ((φ x 0 - φ y 0) + L * intVec n 0)| := abs_nonneg _
      have hnn1 : 0 ≤ |Real.sqrt Real.pi * ((φ x 1 - φ y 1) + L * intVec n 1)| := abs_nonneg _
      have hnn2 : 0 ≤ |Real.sqrt Real.pi * ((φ x 2 - φ y 2) + L * intVec n 2)| := abs_nonneg _
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, intVec_0, intVec_1, intVec_2] at hscaled hnn0 hnn1 hnn2 ⊢ <;> linarith
  have hce := cohn_elkies_cube terms hL_pos A hnonpos hhat_nn hf0_nn
  rw [hcard] at hce
  have hL3 : L ^ 3 = ((31 / 20 : ℝ) ^ 3 / (Real.pi * Real.sqrt Real.pi)) * (2 * s + 2) ^ 3 := by
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    dsimp [L, α]
    have hpow3 : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      calc Real.sqrt Real.pi ^ 3 = Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi := by ring
        _ = Real.pi * Real.sqrt Real.pi := by rw [hsq]
    have hne : Real.sqrt Real.pi ≠ 0 := ne_of_gt hsqrt_pos
    calc (31 / (20 * Real.sqrt Real.pi) * (2 * s + 2)) ^ 3
        = (31 / 20 : ℝ) ^ 3 / Real.sqrt Real.pi ^ 3 * (2 * s + 2) ^ 3 := by field_simp [hne]
      _ = (31 / 20 : ℝ) ^ 3 / (Real.pi * Real.sqrt Real.pi) * (2 * s + 2) ^ 3 := by rw [hpow3]
  rw [hL3] at hce
  have hdiv := (le_div_iff₀ hhat_pos).mpr hce
  calc (F.card : ℝ)
      ≤ ((31 / 20 : ℝ) ^ 3 / (Real.pi * Real.sqrt Real.pi) * (2 * s + 2) ^ 3 * evalHerm3D terms 0) /
          evalHerm3DHat terms 0 := hdiv
    _ = ((31 / 20 : ℝ) ^ 3 / (Real.pi * Real.sqrt Real.pi) *
          (evalHerm3D terms 0 / evalHerm3DHat terms 0)) * (2 * s + 2) ^ 3 := by ring

/-- Every packing `X` is locally finite (intersections with bounded cubes are finite). -/
lemma packing_cube_finite
    (terms : List (ℝ × ℕ × ℕ × ℕ))
    (hhat_nn : ∀ u : Fin 3 → ℝ, 0 ≤ evalHerm3DHat terms u)
    (hhat_pos : 0 < evalHerm3DHat terms 0)
    (hf0_nn : 0 ≤ evalHerm3D terms 0)
    (hext : ∀ x : Fin 3 → ℝ,
      31 / 10 ≤ |Real.sqrt Real.pi * x 0| + |Real.sqrt Real.pi * x 1| + |Real.sqrt Real.pi * x 2| →
      evalHerm3D terms x ≤ 0)
    {X : Set E} (hX : Packing X) (c : E) {s : ℝ} (hs : 0 < s) :
    ({x ∈ X | ∀ i : Fin 3, |x i - c i| ≤ s}).Finite := by
  by_contra hinf
  let B : ℝ := ((31 / 20 : ℝ) ^ 3 / (Real.pi * Real.sqrt Real.pi) *
    (evalHerm3D terms 0 / evalHerm3DHat terms 0)) * (2 * s + 2) ^ 3
  let N : ℕ := Nat.floor (max B 0) + 1
  rcases Set.Infinite.exists_subset_card_eq hinf N with ⟨F, hFsub, hFcard⟩
  have hFX : (F : Set E) ⊆ X := fun x hx => (hFsub hx).1
  have hFcube : ∀ x ∈ F, ∀ i : Fin 3, |x i - c i| ≤ s := fun x hx => (hFsub hx).2
  have hle := packing_cube_finset_card_le terms hhat_nn hhat_pos hf0_nn hext hX c hs F hFX hFcube
  rw [hFcard] at hle
  have hlt : max B 0 < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one (max B 0)
  have hBle : B ≤ max B 0 := le_max_left B 0
  change (N : ℝ) ≤ B at hle
  linarith

/-- Half-open grid cell `[2sk₀, 2s(k₀+1)) × [2sk₁, 2s(k₁+1)) × [2sk₂, 2s(k₂+1))` in `E`. -/
def gridCell (s : ℝ) (k : ℤ × ℤ × ℤ) : Set E :=
  { y : E | ∀ i : Fin 3, (2 * s) * intVec k i ≤ y i ∧ y i < (2 * s) * (intVec k i + 1) }

lemma volume_gridCell {s : ℝ} (hs : 0 < s) (k : ℤ × ℤ × ℤ) :
    volume (gridCell s k) = ENNReal.ofReal ((2 * s) ^ 3) := by
  have hmp : MeasurePreserving (WithLp.ofLp : E → (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let box : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun i : Fin 3 => Set.Ico ((2 * s) * intVec k i) ((2 * s) * (intVec k i + 1))
  have hpre : (WithLp.ofLp : E → (Fin 3 → ℝ)) ⁻¹' box = gridCell s k := by
    ext y; simp [box, gridCell]
  have hmeas : MeasurableSet box :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico]
  have hlen : ∀ i : Fin 3, (2 * s) * (intVec k i + 1) - (2 * s) * intVec k i = 2 * s := by
    intro i; ring
  simp_rw [hlen]
  rw [Fin.prod_univ_three, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma measurableSet_gridCell (s : ℝ) (k : ℤ × ℤ × ℤ) : MeasurableSet (gridCell s k) := by
  let box : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun i : Fin 3 => Set.Ico ((2 * s) * intVec k i) ((2 * s) * (intVec k i + 1))
  have hpre : (WithLp.ofLp : E → (Fin 3 → ℝ)) ⁻¹' box = gridCell s k := by
    ext y; simp [box, gridCell]
  rw [← hpre]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (PiLp.continuous_ofLp 2 _).measurable

lemma pairwiseDisjoint_gridCell {s : ℝ} (hs : 0 < s) :
    Set.PairwiseDisjoint (Set.univ : Set (ℤ × ℤ × ℤ)) (gridCell s) := by
  intro k1 _ k2 _ hne
  change Disjoint (gridCell s k1) (gridCell s k2)
  rw [Set.disjoint_left]
  intro y hy1 hy2
  apply hne
  rcases k1 with ⟨a0, a1, a2⟩
  rcases k2 with ⟨b0, b1, b2⟩
  have h01 : (a0 : ℝ) < (b0 : ℝ) + 1 := by have h1 := hy1 0; have h2 := hy2 0; simp only [intVec_0] at h1 h2; nlinarith
  have h02 : (b0 : ℝ) < (a0 : ℝ) + 1 := by have h1 := hy1 0; have h2 := hy2 0; simp only [intVec_0] at h1 h2; nlinarith
  have h11 : (a1 : ℝ) < (b1 : ℝ) + 1 := by have h1 := hy1 1; have h2 := hy2 1; simp only [intVec_1] at h1 h2; nlinarith
  have h12 : (b1 : ℝ) < (a1 : ℝ) + 1 := by have h1 := hy1 1; have h2 := hy2 1; simp only [intVec_1] at h1 h2; nlinarith
  have h21 : (a2 : ℝ) < (b2 : ℝ) + 1 := by have h1 := hy1 2; have h2 := hy2 2; simp only [intVec_2] at h1 h2; nlinarith
  have h22 : (b2 : ℝ) < (a2 : ℝ) + 1 := by have h1 := hy1 2; have h2 := hy2 2; simp only [intVec_2] at h1 h2; nlinarith
  have e0 : a0 = b0 := by
    have h1 : a0 < b0 + 1 := by exact_mod_cast h01
    have h2 : b0 < a0 + 1 := by exact_mod_cast h02
    omega
  have e1 : a1 = b1 := by
    have h1 : a1 < b1 + 1 := by exact_mod_cast h11
    have h2 : b1 < a1 + 1 := by exact_mod_cast h12
    omega
  have e2 : a2 = b2 := by
    have h1 : a2 < b2 + 1 := by exact_mod_cast h21
    have h2 : b2 < a2 + 1 := by exact_mod_cast h22
    omega
  simp [e0, e1, e2]

/-- MAIN ANALYTIC-GEOMETRIC REDUCTION THEOREM:
    Any valid 3D even-Hermite Cohn–Elkies witness yields the global translative packing density
    upper bound `deltaT ≤ ENNReal.ofReal ((29791 / 6000) / (π * √π) * (f(0) / f̂(0)))`. -/
theorem deltaT_le_of_witness
    (terms : List (ℝ × ℕ × ℕ × ℕ))
    (hhat_nn : ∀ u : Fin 3 → ℝ, 0 ≤ evalHerm3DHat terms u)
    (hhat_pos : 0 < evalHerm3DHat terms 0)
    (hf0_nn : 0 ≤ evalHerm3D terms 0)
    (hext : ∀ x : Fin 3 → ℝ,
      31 / 10 ≤ |Real.sqrt Real.pi * x 0| + |Real.sqrt Real.pi * x 1| + |Real.sqrt Real.pi * x 2| →
      evalHerm3D terms x ≤ 0) :
    deltaT ≤ ENNReal.ofReal
      ((29791 / 6000 : ℝ) / (Real.pi * Real.sqrt Real.pi) *
        (evalHerm3D terms 0 / evalHerm3DHat terms 0)) := by
  let b : ℝ := (31 / 20 : ℝ) ^ 3 / (Real.pi * Real.sqrt Real.pi) *
    (evalHerm3D terms 0 / evalHerm3DHat terms 0)
  let C : ℝ := (29791 / 6000 : ℝ) / (Real.pi * Real.sqrt Real.pi) *
    (evalHerm3D terms 0 / evalHerm3DHat terms 0)
  have hC_eq : C = (4 / 3 : ℝ) * b := by dsimp [C, b]; ring
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hb_nn : 0 ≤ b := by
    dsimp [b]
    have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  -- Show upperDensity X ≤ ENNReal.ofReal C for every packing X!
  unfold deltaT
  refine iSup_le fun X => iSup_le fun hX => ?_
  -- Step 1: For every fixed s > 0, upperDensity X ≤ ENNReal.ofReal (C * (1 + 2 / s)^3).
  have h_fixed_s : ∀ s : ℝ, 0 < s → upperDensity X ≤ ENNReal.ofReal (C * (1 + 2 / s) ^ 3) := by
    intro s hs
    have hball_bound : ∀ R : ℝ, 0 < R →
        volume ((X + Oct) ∩ Metric.ball (0 : E) R) / volume (Metric.ball (0 : E) R) ≤
        ENNReal.ofReal (C * (1 + 2 / s) ^ 3 * (1 + 4 * s / R) ^ 3) := by
      intro R hR
      let K : ℤ := ↑(Nat.ceil (R / (2 * s))) + 1
      let I : Finset ℤ := Finset.Icc (-K) K
      let allCells : Finset (ℤ × ℤ × ℤ) := I ×ˢ (I ×ˢ I)
      classical
      let active : Finset (ℤ × ℤ × ℤ) :=
        allCells.filter (fun k => (gridCell s k ∩ Metric.ball (0 : E) R).Nonempty)
      -- Every point in Metric.ball 0 R belongs to gridCell s k for some k ∈ active!
      have hcover_ball : Metric.ball (0 : E) R ⊆ ⋃ k ∈ active, gridCell s k := by
        intro y hy
        let k : ℤ × ℤ × ℤ := (⌊y 0 / (2 * s)⌋, ⌊y 1 / (2 * s)⌋, ⌊y 2 / (2 * s)⌋)
        have hy_cell : y ∈ gridCell s k := by
          intro i
          have h2s : 0 < 2 * s := by linarith
          fin_cases i <;>
            dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
            simp only [k, intVec_0, intVec_1, intVec_2]
          · constructor
            · have h := (le_div_iff₀ h2s).mp (Int.floor_le (y 0 / (2 * s))); linarith
            · have h := (div_lt_iff₀ h2s).mp (Int.lt_floor_add_one (y 0 / (2 * s))); linarith
          · constructor
            · have h := (le_div_iff₀ h2s).mp (Int.floor_le (y 1 / (2 * s))); linarith
            · have h := (div_lt_iff₀ h2s).mp (Int.lt_floor_add_one (y 1 / (2 * s))); linarith
          · constructor
            · have h := (le_div_iff₀ h2s).mp (Int.floor_le (y 2 / (2 * s))); linarith
            · have h := (div_lt_iff₀ h2s).mp (Int.lt_floor_add_one (y 2 / (2 * s))); linarith
        have hk_mem : k ∈ allCells := by
          have hbound_i : ∀ i : Fin 3, -K ≤ ⌊y i / (2 * s)⌋ ∧ ⌊y i / (2 * s)⌋ ≤ K := by
            intro i
            have hnorm : |y i| < R := by
              have hle : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
              have hball : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
              linarith
            have h2s : 0 < 2 * s := by linarith
            have hdiv : |y i / (2 * s)| < R / (2 * s) := by
              rw [abs_div, abs_of_pos h2s]; exact div_lt_div_of_pos_right hnorm h2s
            have hceil : R / (2 * s) ≤ (Nat.ceil (R / (2 * s)) : ℝ) := Nat.le_ceil _
            have habs_lt : -(Nat.ceil (R / (2 * s)) : ℝ) < y i / (2 * s) ∧
                y i / (2 * s) < (Nat.ceil (R / (2 * s)) : ℝ) := by
              have := abs_lt.mp hdiv; constructor <;> linarith
            constructor
            · have hle : ((-K : ℤ) : ℝ) ≤ y i / (2 * s) := by
                simp only [K, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
                linarith
              exact Int.le_floor.mpr hle
            · have hlt : y i / (2 * s) < ((K : ℤ) : ℝ) := by
                simp only [K, Int.cast_add, Int.cast_natCast, Int.cast_one]
                linarith
              exact le_of_lt (Int.floor_lt.mpr hlt)
          simp only [allCells, I, Finset.mem_product, Finset.mem_Icc, k]
          exact ⟨hbound_i 0, hbound_i 1, hbound_i 2⟩
        have hk_act : k ∈ active := by
          dsimp [active]; rw [Finset.mem_filter]
          exact ⟨hk_mem, ⟨y, hy_cell, hy⟩⟩
        exact Set.mem_biUnion hk_act hy_cell
      -- Per-cell volume bound!
      have hcell_vol : ∀ k : ℤ × ℤ × ℤ,
          volume ((X + Oct) ∩ gridCell s k) ≤ ENNReal.ofReal (C * (2 * s + 4) ^ 3) := by
        intro k
        let ck : E := !₂[(2 * s) * (intVec k 0 + 1 / 2), (2 * s) * (intVec k 1 + 1 / 2), (2 * s) * (intVec k 2 + 1 / 2)]
        have hfin := packing_cube_finite terms hhat_nn hhat_pos hf0_nn hext hX ck (by linarith : 0 < s + 1)
        let Fk : Finset E := hfin.toFinset
        have hsub : (X + Oct) ∩ gridCell s k ⊆ ⋃ x ∈ Fk, (x + ·) '' Oct := by
          intro y ⟨hyXT, hyCell⟩
          rcases Set.mem_add.mp hyXT with ⟨x, hxX, t, htOct, rfl⟩
          have hxFk : x ∈ Fk := by
            rw [Set.Finite.mem_toFinset]
            refine ⟨hxX, fun i => ?_⟩
            have hcell_i := hyCell i
            have ht_i := mem_Oct_abs_le_one htOct i
            have hck_i : ck i = (2 * s) * (intVec k i + 1 / 2) := by
              fin_cases i <;> simp [ck]
            rw [hck_i, abs_le]
            have ht_b := abs_le.mp ht_i
            have hy_add : (x + t) i = x i + t i := rfl
            rw [hy_add] at hcell_i
            constructor <;> linarith
          exact Set.mem_biUnion hxFk ⟨t, htOct, rfl⟩
        have hcard_le := packing_cube_finset_card_le terms hhat_nn hhat_pos hf0_nn hext hX ck
          (by linarith : 0 < s + 1) Fk
          (fun x hx => (hfin.mem_toFinset.mp hx).1)
          (fun x hx => (hfin.mem_toFinset.mp hx).2)
        have hcard_le' : (Fk.card : ℝ) ≤ b * (2 * s + 4) ^ 3 := by
          have : 2 * (s + 1) + 2 = 2 * s + 4 := by ring
          rw [this] at hcard_le; exact hcard_le
        calc volume ((X + Oct) ∩ gridCell s k)
            ≤ volume (⋃ x ∈ Fk, (x + ·) '' Oct) := measure_mono hsub
          _ ≤ ∑ x ∈ Fk, volume ((x + ·) '' Oct) := measure_biUnion_finset_le Fk _
          _ = ∑ _x ∈ Fk, volume Oct := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have himg : (x + ·) '' Oct = (fun y => (-x) + y) ⁻¹' Oct := by ext y; constructor <;> [rintro ⟨t, ht, rfl⟩; intro hy]; simp [ht]; exact ⟨(-x) + y, hy, add_neg_cancel_left x y⟩
              rw [himg, measure_preimage_add]
          _ ≤ ∑ _x ∈ Fk, ENNReal.ofReal (4 / 3) :=
              Finset.sum_le_sum fun _ _ => volume_Oct_le
          _ = (Fk.card : ℝ≥0∞) * ENNReal.ofReal (4 / 3) := by simp
          _ = ENNReal.ofReal ((Fk.card : ℝ) * (4 / 3)) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (C * (2 * s + 4) ^ 3) := by
              apply ENNReal.ofReal_le_ofReal
              rw [hC_eq]
              nlinarith
      -- Bound active.card * (2s)^3 ≤ volume (Metric.ball 0 (R + 4*s))!
      have hactive_sub : (⋃ k ∈ active, gridCell s k) ⊆ Metric.ball (0 : E) (R + 4 * s) := by
        intro y hy
        rcases Set.mem_iUnion₂.mp hy with ⟨k, hk, hyk⟩
        have hne : (gridCell s k ∩ Metric.ball (0 : E) R).Nonempty := by
          dsimp [active] at hk; exact (Finset.mem_filter.mp hk).2
        rcases hne with ⟨z, hzk, hzB⟩
        have hz_norm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hzB
        have hdiff_coord : ∀ i : Fin 3, |y i - z i| ≤ 2 * s := by
          intro i
          have h1 := hyk i; have h2 := hzk i
          rw [abs_le]; constructor <;> linarith
        have hdiff_norm : ‖y - z‖ < 4 * s := by
          have hsq : ‖y - z‖ ^ 2 ≤ 12 * s ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Fin.sum_univ_three, Real.norm_eq_abs, PiLp.sub_apply]
            have h0 := hdiff_coord 0
            have h1 := hdiff_coord 1
            have h2 := hdiff_coord 2
            nlinarith [abs_nonneg (y 0 - z 0), abs_nonneg (y 1 - z 1), abs_nonneg (y 2 - z 2)]
          have h4 : 12 * s ^ 2 < (4 * s) ^ 2 := by nlinarith
          have hlt : ‖y - z‖ ^ 2 < (4 * s) ^ 2 := lt_of_le_of_lt hsq h4
          nlinarith [norm_nonneg (y - z)]
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖y‖ = ‖(y - z) + z‖ := by abel_nf
          _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
          _ < 4 * s + R := add_lt_add hdiff_norm hz_norm
          _ = R + 4 * s := add_comm _ _
      have hcard_ball : (active.card : ℝ≥0∞) * ENNReal.ofReal ((2 * s) ^ 3) ≤
          volume (Metric.ball (0 : E) (R + 4 * s)) := by
        have hdisj : (active : Set (ℤ × ℤ × ℤ)).PairwiseDisjoint (gridCell s) :=
          (pairwiseDisjoint_gridCell hs).subset (Set.subset_univ _)
        calc (active.card : ℝ≥0∞) * ENNReal.ofReal ((2 * s) ^ 3)
            = ∑ _k ∈ active, ENNReal.ofReal ((2 * s) ^ 3) := by simp
          _ = ∑ k ∈ active, volume (gridCell s k) :=
              Finset.sum_congr rfl fun k _ => (volume_gridCell hs k).symm
          _ = volume (⋃ k ∈ active, gridCell s k) :=
              (measure_biUnion_finset hdisj fun k _ => measurableSet_gridCell s k).symm
          _ ≤ volume (Metric.ball (0 : E) (R + 4 * s)) := measure_mono hactive_sub
      -- Combine numerator and denominator!
      have hnum : volume ((X + Oct) ∩ Metric.ball (0 : E) R) ≤
          (active.card : ℝ≥0∞) * ENNReal.ofReal (C * (2 * s + 4) ^ 3) := by
        have hsub : (X + Oct) ∩ Metric.ball (0 : E) R ⊆ ⋃ k ∈ active, ((X + Oct) ∩ gridCell s k) := by
          intro y ⟨hyXT, hyB⟩
          rcases Set.mem_iUnion₂.mp (hcover_ball hyB) with ⟨k, hk, hyk⟩
          exact Set.mem_biUnion hk ⟨hyXT, hyk⟩
        calc volume ((X + Oct) ∩ Metric.ball (0 : E) R)
            ≤ volume (⋃ k ∈ active, ((X + Oct) ∩ gridCell s k)) := measure_mono hsub
          _ ≤ ∑ k ∈ active, volume ((X + Oct) ∩ gridCell s k) := measure_biUnion_finset_le active _
          _ ≤ ∑ _k ∈ active, ENNReal.ofReal (C * (2 * s + 4) ^ 3) :=
              Finset.sum_le_sum fun k _ => hcell_vol k
          _ = (active.card : ℝ≥0∞) * ENNReal.ofReal (C * (2 * s + 4) ^ 3) := by simp
      have h2s3_pos : 0 < (2 * s) ^ 3 := by positivity
      have h2s3_ne0 : ENNReal.ofReal ((2 * s) ^ 3) ≠ 0 := (ENNReal.ofReal_pos.mpr h2s3_pos).ne'
      have h2s3_top : ENNReal.ofReal ((2 * s) ^ 3) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hcard_div : (active.card : ℝ≥0∞) ≤
          volume (Metric.ball (0 : E) (R + 4 * s)) / ENNReal.ofReal ((2 * s) ^ 3) :=
        (ENNReal.le_div_iff_mul_le (Or.inl h2s3_ne0) (Or.inl h2s3_top)).mpr hcard_ball
      have hvol_ratio :
          volume (Metric.ball (0 : E) (R + 4 * s)) / volume (Metric.ball (0 : E) R) =
          ENNReal.ofReal ((1 + 4 * s / R) ^ 3) := by
        rw [EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_ball_fin_three]
        have hpi43_pos : 0 < Real.pi * 4 / 3 := by positivity
        have hpi43_ne0 : ENNReal.ofReal (Real.pi * 4 / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr hpi43_pos).ne'
        have hpi43_top : ENNReal.ofReal (Real.pi * 4 / 3) ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [ENNReal.mul_div_mul_right _ _ hpi43_ne0 hpi43_top]
        rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ R + 4 * s),
            ← ENNReal.ofReal_pow hR.le,
            ← ENNReal.ofReal_div_of_pos (pow_pos hR 3)]
        congr 1
        rw [← div_pow]
        congr 1
        field_simp [ne_of_gt hR]
      have hball_ne0 : volume (Metric.ball (0 : E) R) ≠ 0 := by
        rw [EuclideanSpace.volume_ball_fin_three]
        exact mul_ne_zero (pow_ne_zero 3 (ENNReal.ofReal_pos.mpr hR).ne')
          (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hball_top : volume (Metric.ball (0 : E) R) ≠ ⊤ := by
        rw [EuclideanSpace.volume_ball_fin_three]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
      calc volume ((X + Oct) ∩ Metric.ball (0 : E) R) / volume (Metric.ball (0 : E) R)
          ≤ ((active.card : ℝ≥0∞) * ENNReal.ofReal (C * (2 * s + 4) ^ 3)) / volume (Metric.ball (0 : E) R) :=
            ENNReal.div_le_div_right hnum _
        _ ≤ ((volume (Metric.ball (0 : E) (R + 4 * s)) / ENNReal.ofReal ((2 * s) ^ 3)) *
              ENNReal.ofReal (C * (2 * s + 4) ^ 3)) / volume (Metric.ball (0 : E) R) := by
            gcongr
        _ = (volume (Metric.ball (0 : E) (R + 4 * s)) / volume (Metric.ball (0 : E) R)) *
              (ENNReal.ofReal (C * (2 * s + 4) ^ 3) / ENNReal.ofReal ((2 * s) ^ 3)) := by
            simp only [div_eq_mul_inv]; ring
        _ = ENNReal.ofReal ((1 + 4 * s / R) ^ 3) *
              ENNReal.ofReal ((C * (2 * s + 4) ^ 3) / (2 * s) ^ 3) := by
            rw [hvol_ratio, ENNReal.ofReal_div_of_pos h2s3_pos]
        _ = ENNReal.ofReal ((1 + 4 * s / R) ^ 3 * ((C * (2 * s + 4) ^ 3) / (2 * s) ^ 3)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (C * (1 + 2 / s) ^ 3 * (1 + 4 * s / R) ^ 3) := by
            congr 1
            have h2s : (2 * s + 4) / (2 * s) = 1 + 2 / s := by field_simp [ne_of_gt hs]; ring
            calc (1 + 4 * s / R) ^ 3 * ((C * (2 * s + 4) ^ 3) / (2 * s) ^ 3)
                = C * ((2 * s + 4) / (2 * s)) ^ 3 * (1 + 4 * s / R) ^ 3 := by rw [div_pow]; ring
              _ = C * (1 + 2 / s) ^ 3 * (1 + 4 * s / R) ^ 3 := by rw [h2s]
    -- Take limsup as R → ∞!
    have htendR : Tendsto (fun R : ℝ => ENNReal.ofReal (C * (1 + 2 / s) ^ 3 * (1 + 4 * s / R) ^ 3))
        atTop (nhds (ENNReal.ofReal (C * (1 + 2 / s) ^ 3))) := by
      have h1 : Tendsto (fun R : ℝ => 4 * s / R) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun R : ℝ => C * (1 + 2 / s) ^ 3 * (1 + 4 * s / R) ^ 3)
          atTop (nhds (C * (1 + 2 / s) ^ 3 * (1 + 0) ^ 3)) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.add h1).pow 3)
      simp only [add_zero, one_pow, mul_one] at h2
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
    have hle_ev : (fun R : ℝ => volume ((X + Oct) ∩ Metric.ball (0 : E) R) / volume (Metric.ball (0 : E) R))
        ≤ᶠ[atTop] (fun R : ℝ => ENNReal.ofReal (C * (1 + 2 / s) ^ 3 * (1 + 4 * s / R) ^ 3)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact hball_bound R hR
    calc upperDensity X
        ≤ limsup (fun R : ℝ => ENNReal.ofReal (C * (1 + 2 / s) ^ 3 * (1 + 4 * s / R) ^ 3)) atTop :=
          limsup_le_limsup hle_ev
      _ = ENNReal.ofReal (C * (1 + 2 / s) ^ 3) := htendR.limsup_eq
  -- Step 2: Let s → ∞!
  have htendS : Tendsto (fun s : ℝ => ENNReal.ofReal (C * (1 + 2 / s) ^ 3)) atTop (nhds (ENNReal.ofReal C)) := by
    have h1 : Tendsto (fun s : ℝ => 2 / s) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun s : ℝ => C * (1 + 2 / s) ^ 3) atTop (nhds (C * (1 + 0) ^ 3)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add h1).pow 3)
    simp only [add_zero, one_pow, mul_one] at h2
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
  exact ge_of_tendsto htendS (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; exact h_fixed_s s hs)

end Octahedron
