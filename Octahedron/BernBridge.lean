module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Octahedron.CholeskyNat
public import Octahedron.GramCore
public import Octahedron.BernsteinNat
public import Octahedron.BernsteinTree
public import Octahedron.WitnessData

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Octahedron.BernBridge

Exact algebraic bridge connecting `P_monom_scaled` on Chart 1 (degree 15) to the 2D+1D
biased GMP-`Nat` Bernstein root grid (and supplying `flatMonoms`, `filterDeg`, and `choose30`
shared with Chart 2's exact 3D-simplex proof in `Octahedron.Chart2Core`):
- Homogeneous 2D polynomial algebra (`evalHom2D`, `mulHomLin`, `mulHomLinIter`, `addHom2D`, `scaleHom2D`)
- Nested Horner builder (`buildHornerA`, `buildHornerB`, `buildChartLevel`) from `monomOrbitData`
- O(1) literal Pascal table (`pascalTbl31`, `choose30`) and 1D radial Bernstein lift
- Pure GMP-`Nat` entrywise upper-bound checker `checkRootUpperRange` + `evalB21_ge_of_levels`.

Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Octahedron

open scoped BigOperators

/-! ### Part 1: Homogeneous 2D Polynomial Algebra `evalHom2D` -/

def homGet (A : List (List SNat)) (c t : Nat) : SNat :=
  (A.getD c []).getD t (SNat.p 0)

/-- Evaluate a degree-`D` homogeneous 2D polynomial `A[c][t]` at `(p0, p1, p2)`:
    `∑ c ≤ D, ∑ t ≤ D - c, A[c][t] * p0^(D - c - t) * p1^t * p2^c`. -/
noncomputable def evalHom2D (D : Nat) (A : List (List SNat)) (p0 p1 p2 : ℝ) : ℝ :=
  ∑ c ∈ Finset.range (D + 1), ∑ t ∈ Finset.range (D + 1 - c),
    (homGet A c t).toReal * p0 ^ (D - c - t) * p1 ^ t * p2 ^ c

def zeroHom2D (D : Nat) : List (List SNat) :=
  (List.range (Nat.add D 1)).map fun c =>
    (List.range (Nat.add (Nat.sub D c) 1)).map fun _ => SNat.p 0

def constHom2D (v : SNat) : List (List SNat) := [[v]]

def addHom2D (D : Nat) (A B : List (List SNat)) : List (List SNat) :=
  (List.range (Nat.add D 1)).map fun c =>
    (List.range (Nat.add (Nat.sub D c) 1)).map fun t =>
      snatAdd (homGet A c t) (homGet B c t)

def scaleHom2D (s : SNat) (D : Nat) (A : List (List SNat)) : List (List SNat) :=
  (List.range (Nat.add D 1)).map fun c =>
    (List.range (Nat.add (Nat.sub D c) 1)).map fun t =>
      snatMul s (homGet A c t)

/-- Multiply a degree-`D` homogeneous 2D polynomial by `(c0*p0 + c1*p1 + c2*p2)` (degree `D + 1`). -/
def mulHomLin (c0 c1 c2 : Nat) (D : Nat) (A : List (List SNat)) : List (List SNat) :=
  (List.range (Nat.add D 2)).map fun c =>
    (List.range (Nat.add (Nat.sub (Nat.add D 1) c) 1)).map fun t =>
      let t0 := if Nat.ble (Nat.add c t) D then snatScaleN c0 (homGet A c t) else SNat.p 0
      let t1 := if Nat.ble 1 t then snatScaleN c1 (homGet A c (Nat.sub t 1)) else SNat.p 0
      let t2 := if Nat.ble 1 c then snatScaleN c2 (homGet A (Nat.sub c 1) t) else SNat.p 0
      snatAdd (snatAdd t0 t1) t2

def mulHomLinIter (c0 c1 c2 : Nat) : Nat → Nat → List (List SNat) → List (List SNat)
  | 0, _, A => A
  | k + 1, D, A => mulHomLinIter c0 c1 c2 k (Nat.add D 1) (mulHomLin c0 c1 c2 D A)

def powHomLin (c0 c1 c2 : Nat) (k : Nat) : List (List SNat) :=
  mulHomLinIter c0 c1 c2 k 0 (constHom2D (SNat.p 1))

lemma evalHom2D_const (v : SNat) (p0 p1 p2 : ℝ) : evalHom2D 0 (constHom2D v) p0 p1 p2 = v.toReal := by
  simp [evalHom2D, constHom2D, homGet]

lemma homGet_add (D c t : Nat) (hc : c ≤ D) (ht : t ≤ D - c) (A B : List (List SNat)) :
    (homGet (addHom2D D A B) c t).toReal = (homGet A c t).toReal + (homGet B c t).toReal := by
  simp only [homGet, addHom2D, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simp [Nat.add_eq]; omega : c < Nat.add D 1), Option.map_some, Option.getD_some,
    List.getElem?_range (by simp [Nat.add_eq, Nat.sub_eq]; omega : t < Nat.add (Nat.sub D c) 1),
    snatAdd_toReal]

lemma evalHom2D_add (D : Nat) (A B : List (List SNat)) (p0 p1 p2 : ℝ) :
    evalHom2D D (addHom2D D A B) p0 p1 p2 = evalHom2D D A p0 p1 p2 + evalHom2D D B p0 p1 p2 := by
  unfold evalHom2D
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hc' : c ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have ht' : t ≤ D - c := by have := Finset.mem_range.mp ht; omega
  rw [homGet_add D c t hc' ht' A B]; ring

lemma homGet_scale (s : SNat) (D c t : Nat) (hc : c ≤ D) (ht : t ≤ D - c) (A : List (List SNat)) :
    (homGet (scaleHom2D s D A) c t).toReal = s.toReal * (homGet A c t).toReal := by
  simp only [homGet, scaleHom2D, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simp [Nat.add_eq]; omega : c < Nat.add D 1), Option.map_some, Option.getD_some,
    List.getElem?_range (by simp [Nat.add_eq, Nat.sub_eq]; omega : t < Nat.add (Nat.sub D c) 1),
    snatMul_toReal]

lemma evalHom2D_scale (s : SNat) (D : Nat) (A : List (List SNat)) (p0 p1 p2 : ℝ) :
    evalHom2D D (scaleHom2D s D A) p0 p1 p2 = s.toReal * evalHom2D D A p0 p1 p2 := by
  unfold evalHom2D
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hc' : c ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have ht' : t ≤ D - c := by have := Finset.mem_range.mp ht; omega
  rw [homGet_scale s D c t hc' ht' A]; ring

lemma homGet_mulHomLin (c0 c1 c2 D c t : Nat) (hc : c ≤ D + 1) (ht : t ≤ D + 1 - c)
    (A : List (List SNat)) :
    (homGet (mulHomLin c0 c1 c2 D A) c t).toReal =
      (if c + t ≤ D then (c0 : ℝ) * (homGet A c t).toReal else 0) +
      (if 1 ≤ t then (c1 : ℝ) * (homGet A c (t - 1)).toReal else 0) +
      (if 1 ≤ c then (c2 : ℝ) * (homGet A (c - 1) t).toReal else 0) := by
  simp only [homGet, mulHomLin, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simp [Nat.add_eq]; omega : c < Nat.add D 2), Option.map_some, Option.getD_some,
    List.getElem?_range (by simp [Nat.add_eq, Nat.sub_eq]; omega : t < Nat.add (Nat.sub (Nat.add D 1) c) 1),
    snatAdd_toReal]
  congr 1
  · congr 1
    · by_cases h : c + t ≤ D
      · have hb : Nat.ble (Nat.add c t) D = true := Nat.ble_eq.mpr (by simpa [Nat.add_eq] using h)
        simp only [hb, ↓reduceIte, h, snatScaleN_toReal]
      · have hb : Nat.ble (Nat.add c t) D = false := by
          cases hc' : Nat.ble (Nat.add c t) D
          · rfl
          · exfalso; exact h (by simpa [Nat.add_eq] using Nat.ble_eq.mp hc')
        simp only [hb, Bool.false_eq_true, ↓reduceIte, h, SNat.toReal, Nat.cast_zero]
    · by_cases h : 1 ≤ t
      · have hb : Nat.ble 1 t = true := Nat.ble_eq.mpr h
        simp only [hb, ↓reduceIte, h, snatScaleN_toReal, Nat.sub_eq]
      · have hb : Nat.ble 1 t = false := by
          cases hc' : Nat.ble 1 t
          · rfl
          · exfalso; exact h (Nat.ble_eq.mp hc')
        simp only [hb, Bool.false_eq_true, ↓reduceIte, h, SNat.toReal, Nat.cast_zero]
  · by_cases h : 1 ≤ c
    · have hb : Nat.ble 1 c = true := Nat.ble_eq.mpr h
      simp only [hb, ↓reduceIte, h, snatScaleN_toReal, Nat.sub_eq]
    · have hb : Nat.ble 1 c = false := by
        cases hc' : Nat.ble 1 c
        · rfl
        · exfalso; exact h (Nat.ble_eq.mp hc')
      simp only [hb, Bool.false_eq_true, ↓reduceIte, h, SNat.toReal, Nat.cast_zero]

/-- Fundamental linear-factor multiplication theorem for `evalHom2D`! -/
theorem evalHom2D_mulHomLin (c0 c1 c2 D : Nat) (A : List (List SNat)) (p0 p1 p2 : ℝ) :
    evalHom2D (D + 1) (mulHomLin c0 c1 c2 D A) p0 p1 p2 =
      ((c0 : ℝ) * p0 + (c1 : ℝ) * p1 + (c2 : ℝ) * p2) * evalHom2D D A p0 p1 p2 := by
  have hsplit : evalHom2D (D + 1) (mulHomLin c0 c1 c2 D A) p0 p1 p2 =
      (∑ c ∈ Finset.range (D + 2), ∑ t ∈ Finset.range (D + 2 - c),
        (if c + t ≤ D then (c0 : ℝ) * (homGet A c t).toReal else 0) *
          p0 ^ (D + 1 - c - t) * p1 ^ t * p2 ^ c) +
      (∑ c ∈ Finset.range (D + 2), ∑ t ∈ Finset.range (D + 2 - c),
        (if 1 ≤ t then (c1 : ℝ) * (homGet A c (t - 1)).toReal else 0) *
          p0 ^ (D + 1 - c - t) * p1 ^ t * p2 ^ c) +
      (∑ c ∈ Finset.range (D + 2), ∑ t ∈ Finset.range (D + 2 - c),
        (if 1 ≤ c then (c2 : ℝ) * (homGet A (c - 1) t).toReal else 0) *
          p0 ^ (D + 1 - c - t) * p1 ^ t * p2 ^ c) := by
    unfold evalHom2D
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun t ht => ?_
    have hc' : c ≤ D + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    have ht' : t ≤ D + 1 - c := by have := Finset.mem_range.mp ht; omega
    rw [homGet_mulHomLin c0 c1 c2 D c t hc' ht' A]; ring
  rw [hsplit]
  have hS0 :
      (∑ c ∈ Finset.range (D + 2), ∑ t ∈ Finset.range (D + 2 - c),
        (if c + t ≤ D then (c0 : ℝ) * (homGet A c t).toReal else 0) *
          p0 ^ (D + 1 - c - t) * p1 ^ t * p2 ^ c) =
      (c0 : ℝ) * p0 * evalHom2D D A p0 p1 p2 := by
    rw [Finset.sum_range_succ]
    have hlast : (∑ t ∈ Finset.range (D + 2 - (D + 1)),
        (if D + 1 + t ≤ D then (c0 : ℝ) * (homGet A (D + 1) t).toReal else 0) *
          p0 ^ (D + 1 - (D + 1) - t) * p1 ^ t * p2 ^ (D + 1)) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        have hnt : ¬(D + 1 + t ≤ D) := by omega
        simp [hnt]
    rw [hlast, add_zero]
    unfold evalHom2D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' : c ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    have hr : D + 2 - c = (D + 1 - c) + 1 := by omega
    rw [hr, Finset.sum_range_succ, Finset.mul_sum]
    have hlast2 : (if c + (D + 1 - c) ≤ D then (c0 : ℝ) * (homGet A c (D + 1 - c)).toReal else 0) *
        p0 ^ (D + 1 - c - (D + 1 - c)) * p1 ^ (D + 1 - c) * p2 ^ c = 0 := by
      have : ¬(c + (D + 1 - c) ≤ D) := by omega
      simp [this]
    rw [hlast2, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ D - c := by have := Finset.mem_range.mp ht; omega
    have hle : c + t ≤ D := by omega
    have hexp : D + 1 - c - t = (D - c - t) + 1 := by omega
    simp only [hle, ↓reduceIte, hexp, pow_succ]
    ring
  have hS1 :
      (∑ c ∈ Finset.range (D + 2), ∑ t ∈ Finset.range (D + 2 - c),
        (if 1 ≤ t then (c1 : ℝ) * (homGet A c (t - 1)).toReal else 0) *
          p0 ^ (D + 1 - c - t) * p1 ^ t * p2 ^ c) =
      (c1 : ℝ) * p1 * evalHom2D D A p0 p1 p2 := by
    rw [Finset.sum_range_succ]
    have hlast : (∑ t ∈ Finset.range (D + 2 - (D + 1)),
        (if 1 ≤ t then (c1 : ℝ) * (homGet A (D + 1) (t - 1)).toReal else 0) *
          p0 ^ (D + 1 - (D + 1) - t) * p1 ^ t * p2 ^ (D + 1)) = 0 := by
      have : D + 2 - (D + 1) = 1 := by omega
      rw [this]; simp
    rw [hlast, add_zero]
    unfold evalHom2D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' : c ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    have hr : D + 2 - c = (D + 1 - c) + 1 := by omega
    rw [hr, Finset.sum_range_succ', Finset.mul_sum]
    have h0' : (if 1 ≤ 0 then (c1 : ℝ) * (homGet A c (0 - 1)).toReal else 0) * p0 ^ (D + 1 - c - 0) * p1 ^ 0 * p2 ^ c = 0 := by simp
    rw [h0', add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hexp : D + 1 - c - (t + 1) = D - c - t := by omega
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel, hexp, pow_succ]
    ring
  have hS2 :
      (∑ c ∈ Finset.range (D + 2), ∑ t ∈ Finset.range (D + 2 - c),
        (if 1 ≤ c then (c2 : ℝ) * (homGet A (c - 1) t).toReal else 0) *
          p0 ^ (D + 1 - c - t) * p1 ^ t * p2 ^ c) =
      (c2 : ℝ) * p2 * evalHom2D D A p0 p1 p2 := by
    rw [Finset.sum_range_succ']
    have h0 : (∑ t ∈ Finset.range (D + 2 - 0),
        (if 1 ≤ 0 then (c2 : ℝ) * (homGet A (0 - 1) t).toReal else 0) *
          p0 ^ (D + 1 - 0 - t) * p1 ^ t * p2 ^ 0) = 0 := Finset.sum_eq_zero fun _ _ => by simp
    rw [h0, add_zero]
    unfold evalHom2D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hr : D + 2 - (c + 1) = D + 1 - c := by omega
    rw [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hexp : D + 1 - (c + 1) - t = D - c - t := by omega
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel, hexp, pow_succ]
    ring
  rw [hS0, hS1, hS2]; ring

lemma evalHom2D_mulHomLinIter (c0 c1 c2 : Nat) : ∀ (k D : Nat) (A : List (List SNat)) (p0 p1 p2 : ℝ),
    evalHom2D (D + k) (mulHomLinIter c0 c1 c2 k D A) p0 p1 p2 =
      ((c0 : ℝ) * p0 + (c1 : ℝ) * p1 + (c2 : ℝ) * p2) ^ k * evalHom2D D A p0 p1 p2
  | 0, D, A, p0, p1, p2 => by simp [mulHomLinIter]
  | k + 1, D, A, p0, p1, p2 => by
    simp only [mulHomLinIter, Nat.add_eq]
    have heq : D + (k + 1) = (D + 1) + k := by omega
    rw [heq, evalHom2D_mulHomLinIter c0 c1 c2 k (D + 1), evalHom2D_mulHomLin, pow_succ']
    ring

lemma evalHom2D_powHomLin (c0 c1 c2 k : Nat) (p0 p1 p2 : ℝ) :
    evalHom2D k (powHomLin c0 c1 c2 k) p0 p1 p2 =
      ((c0 : ℝ) * p0 + (c1 : ℝ) * p1 + (c2 : ℝ) * p2) ^ k := by
  unfold powHomLin
  have h := evalHom2D_mulHomLinIter c0 c1 c2 k 0 (constHom2D (SNat.p 1)) p0 p1 p2
  rw [Nat.zero_add, evalHom2D_const] at h
  simpa [SNat.toReal] using h

/-! ### Part 2: Nested Horner Builder from `monomOrbitData` to 16 Degree-`D` Levels -/

/-- Sum of coefficients in `ts : List (SNat × Nat × Nat × Nat)` matching `(a, b, k)`. -/
def coeffAtTriple (a b k : Nat) : List (SNat × Nat × Nat × Nat) → SNat
  | [] => SNat.p 0
  | (c, a', b', k') :: rest =>
    if Nat.beq a a' && Nat.beq b b' && Nat.beq k k' then snatAdd c (coeffAtTriple a b k rest)
    else coeffAtTriple a b k rest

/-- Expand `monomOrbitData` into flat ordered triples `(c_int, a, b, k)` (816 entries). -/
noncomputable def flatMonoms : List (SNat × Nat × Nat × Nat) :=
  monomOrbitData.flatMap fun (c, k1, k2, k3) =>
    (orbitTriples k1 k2 k3).map fun (a, b, k) => (c, a, b, k)

/-- Filter `flatMonoms` to degree `a + b + k = deg`. -/
def filterDeg (deg : Nat) (ts : List (SNat × Nat × Nat × Nat)) : List (SNat × Nat × Nat × Nat) :=
  ts.filter fun (_, a, b, k) => Nat.beq (Nat.add (Nat.add a b) k) deg

/-- Inner Horner in `(L2, L3)`: builds `∑_{j=0}^{rem} coeff(a, b+j, rem-j) * L2^(r*j) * L3^(r*(rem-j))`
    as a homogeneous 2D polynomial of degree `r * rem`. -/
def buildHornerB (r : Nat) (L2 L3 : Nat × Nat × Nat) (ts : List (SNat × Nat × Nat × Nat))
    (a : Nat) : Nat → Nat → List (List SNat)
  | b, 0 => constHom2D (coeffAtTriple a b 0 ts)
  | b, rem + 1 =>
    let shifted := mulHomLinIter L2.1 L2.2.1 L2.2.2 r (Nat.mul r rem) (buildHornerB r L2 L3 ts a (Nat.add b 1) rem)
    let c0 := coeffAtTriple a b (Nat.add rem 1) ts
    let tail := scaleHom2D c0 (Nat.mul r (Nat.add rem 1)) (powHomLin L3.1 L3.2.1 L3.2.2 (Nat.mul r (Nat.add rem 1)))
    addHom2D (Nat.mul r (Nat.add rem 1)) shifted tail

/-- Outer Horner in `L1`: builds `∑_{i=0}^{rem} L1^(r*i) * buildHornerB(a+i, 0, rem-i)`
    as a homogeneous 2D polynomial of degree `r * rem`. -/
def buildHornerA (r : Nat) (L1 L2 L3 : Nat × Nat × Nat) (ts : List (SNat × Nat × Nat × Nat)) :
    Nat → Nat → List (List SNat)
  | a, 0 => buildHornerB r L2 L3 ts a 0 0
  | a, rem + 1 =>
    let shifted := mulHomLinIter L1.1 L1.2.1 L1.2.2 r (Nat.mul r rem) (buildHornerA r L1 L2 L3 ts (Nat.add a 1) rem)
    let base := buildHornerB r L2 L3 ts a 0 (Nat.add rem 1)
    addHom2D (Nat.mul r (Nat.add rem 1)) shifted base

/-- Build degree-`D` homogeneous array for level `deg`, scaled by `wt` and lifted by `(p0+p1+p2)^(D - r*deg)`. -/
def buildChartLevel (D r : Nat) (L1 L2 L3 : Nat × Nat × Nat)
    (ts : List (SNat × Nat × Nat × Nat)) (deg wt : Nat) : List (List SNat) :=
  let tsDeg := filterDeg deg ts
  let raw := buildHornerA r L1 L2 L3 tsDeg 0 deg
  let scaled := scaleHom2D (SNat.p wt) (Nat.mul r deg) raw
  mulHomLinIter 1 1 1 (Nat.sub D (Nat.mul r deg)) (Nat.mul r deg) scaled

lemma coeffAtTriple_filter (deg a b k : Nat) (habk : a + b + k = deg) :
    ∀ ts : List (SNat × Nat × Nat × Nat),
      coeffAtTriple a b k (filterDeg deg ts) = coeffAtTriple a b k ts
  | [] => rfl
  | (c, a', b', k') :: rest => by
    simp only [filterDeg, List.filter_cons]
    by_cases hd : Nat.beq (Nat.add (Nat.add a' b') k') deg = true
    · simp only [hd, ↓reduceIte, coeffAtTriple]
      have ih := coeffAtTriple_filter deg a b k habk rest
      unfold filterDeg at ih; rw [ih]
    · have hdf : Nat.beq (Nat.add (Nat.add a' b') k') deg = false := by
        cases hc : Nat.beq (Nat.add (Nat.add a' b') k') deg <;> simp_all
      have hne : ¬(a = a' ∧ b = b' ∧ k = k') := by
        intro ⟨h1, h2, h3⟩; subst h1; subst h2; subst h3
        have : Nat.beq (Nat.add (Nat.add a b) k) deg = true := Nat.beq_eq.mpr (by simpa [Nat.add_eq] using habk)
        rw [this] at hdf; simp at hdf
      have hbf : (Nat.beq a a' && Nat.beq b b' && Nat.beq k k') = false := by
        cases h1 : Nat.beq a a' <;> cases h2 : Nat.beq b b' <;> cases h3 : Nat.beq k k' <;> simp
        exact hne ⟨Nat.beq_eq.mp h1, Nat.beq_eq.mp h2, Nat.beq_eq.mp h3⟩
      simp only [hdf, Bool.false_eq_true, ↓reduceIte, coeffAtTriple, hbf]
      exact coeffAtTriple_filter deg a b k habk rest

lemma evalHom2D_buildHornerB (r : Nat) (L2 L3 : Nat × Nat × Nat) (ts : List (SNat × Nat × Nat × Nat))
    (p0 p1 p2 : ℝ) (a : Nat) :
    ∀ (rem b : Nat),
      evalHom2D (r * rem) (buildHornerB r L2 L3 ts a b rem) p0 p1 p2 =
        ∑ j ∈ Finset.range (rem + 1),
          (coeffAtTriple a (b + j) (rem - j) ts).toReal *
            ((L2.1 : ℝ) * p0 + (L2.2.1 : ℝ) * p1 + (L2.2.2 : ℝ) * p2) ^ (r * j) *
            ((L3.1 : ℝ) * p0 + (L3.2.1 : ℝ) * p1 + (L3.2.2 : ℝ) * p2) ^ (r * (rem - j))
  | 0, b => by simp [buildHornerB, evalHom2D_const]
  | rem + 1, b => by
    simp only [buildHornerB, Nat.mul_eq, Nat.add_eq]
    rw [evalHom2D_add, evalHom2D_scale, evalHom2D_powHomLin]
    have hmul : r * (rem + 1) = r * rem + r := by ring
    rw [hmul, evalHom2D_mulHomLinIter, evalHom2D_buildHornerB r L2 L3 ts p0 p1 p2 a rem (b + 1)]
    rw [Finset.mul_sum]; conv_rhs => rw [Finset.sum_range_succ']
    have h0 : (coeffAtTriple a (b + 0) (rem + 1 - 0) ts).toReal *
          ((L2.1 : ℝ) * p0 + (L2.2.1 : ℝ) * p1 + (L2.2.2 : ℝ) * p2) ^ (r * 0) *
          ((L3.1 : ℝ) * p0 + (L3.2.1 : ℝ) * p1 + (L3.2.2 : ℝ) * p2) ^ (r * (rem + 1 - 0)) =
        (coeffAtTriple a b (rem + 1) ts).toReal *
          ((L3.1 : ℝ) * p0 + (L3.2.1 : ℝ) * p1 + (L3.2.2 : ℝ) * p2) ^ (r * rem + r) := by
      rw [← hmul]; simp
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hb : b + 1 + j = b + (j + 1) := by omega
    have hr : rem + 1 - (j + 1) = rem - j := by omega
    have hp : r * (j + 1) = r + r * j := by ring
    rw [hb, hr, hp, pow_add]; ring

lemma evalHom2D_buildHornerA (r : Nat) (L1 L2 L3 : Nat × Nat × Nat) (ts : List (SNat × Nat × Nat × Nat))
    (p0 p1 p2 : ℝ) :
    ∀ (rem a : Nat),
      evalHom2D (r * rem) (buildHornerA r L1 L2 L3 ts a rem) p0 p1 p2 =
        ∑ i ∈ Finset.range (rem + 1), ∑ j ∈ Finset.range (rem - i + 1),
          (coeffAtTriple (a + i) j (rem - i - j) ts).toReal *
            ((L1.1 : ℝ) * p0 + (L1.2.1 : ℝ) * p1 + (L1.2.2 : ℝ) * p2) ^ (r * i) *
            ((L2.1 : ℝ) * p0 + (L2.2.1 : ℝ) * p1 + (L2.2.2 : ℝ) * p2) ^ (r * j) *
            ((L3.1 : ℝ) * p0 + (L3.2.1 : ℝ) * p1 + (L3.2.2 : ℝ) * p2) ^ (r * (rem - i - j))
  | 0, a => by
    have h := evalHom2D_buildHornerB r L2 L3 ts p0 p1 p2 a 0 0
    simpa [buildHornerA] using h
  | rem + 1, a => by
    simp only [buildHornerA, Nat.mul_eq, Nat.add_eq]
    rw [evalHom2D_add]
    have hmul : r * (rem + 1) = r * rem + r := by ring
    rw [hmul, evalHom2D_mulHomLinIter, evalHom2D_buildHornerA r L1 L2 L3 ts p0 p1 p2 rem (a + 1),
        ← hmul, evalHom2D_buildHornerB]
    rw [Finset.mul_sum]; conv_rhs => rw [Finset.sum_range_succ']
    have h0 : ∑ j ∈ Finset.range (rem + 1 - 0 + 1),
          (coeffAtTriple (a + 0) j (rem + 1 - 0 - j) ts).toReal *
            ((L1.1 : ℝ) * p0 + (L1.2.1 : ℝ) * p1 + (L1.2.2 : ℝ) * p2) ^ (r * 0) *
            ((L2.1 : ℝ) * p0 + (L2.2.1 : ℝ) * p1 + (L2.2.2 : ℝ) * p2) ^ (r * j) *
            ((L3.1 : ℝ) * p0 + (L3.2.1 : ℝ) * p1 + (L3.2.2 : ℝ) * p2) ^ (r * (rem + 1 - 0 - j)) =
        ∑ j ∈ Finset.range (rem + 1 + 1),
          (coeffAtTriple a (0 + j) (rem + 1 - j) ts).toReal *
            ((L2.1 : ℝ) * p0 + (L2.2.1 : ℝ) * p1 + (L2.2.2 : ℝ) * p2) ^ (r * j) *
            ((L3.1 : ℝ) * p0 + (L3.2.1 : ℝ) * p1 + (L3.2.2 : ℝ) * p2) ^ (r * (rem + 1 - j)) := by
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have hsub : rem + 1 - (i + 1) = rem - i := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha : a + 1 + i = a + (i + 1) := by omega
    have hp : r * (i + 1) = r + r * i := by ring
    rw [ha, hp, pow_add]; ring

/-- Reassemble `∑_{deg ≤ 15} ∑_{i+j+k = deg} coeffAtTriple(i,j,k,flatMonoms) * f(i,j,k)`
    directly into `P_monom_scaled`! -/
lemma sum_coeffAtTriple_eq (f : Nat → Nat → Nat → ℝ) :
    ∀ (ts : List (SNat × Nat × Nat × Nat)),
    (∀ t ∈ ts, t.2.1 + t.2.2.1 + t.2.2.2 ≤ 15) →
    (∑ deg ∈ Finset.range 16, ∑ i ∈ Finset.range (deg + 1), ∑ j ∈ Finset.range (deg - i + 1),
      (coeffAtTriple i j (deg - i - j) ts).toReal * f i j (deg - i - j)) =
    (ts.map fun (c, a, b, k) => c.toReal * f a b k).sum
  | [], _ => by simp [coeffAtTriple, SNat.toReal]
  | (c, a, b, k) :: rest, hbd => by
    have hh := hbd (c, a, b, k) (List.mem_cons_self ..); dsimp only at hh
    have ht : ∀ t ∈ rest, t.2.1 + t.2.2.1 + t.2.2.2 ≤ 15 :=
      fun t hm => hbd t (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, List.sum_cons]
    rw [← sum_coeffAtTriple_eq f rest ht]
    have hdelta : c.toReal * f a b k =
        ∑ deg ∈ Finset.range 16, ∑ i ∈ Finset.range (deg + 1), ∑ j ∈ Finset.range (deg - i + 1),
          (if i = a ∧ j = b ∧ deg - i - j = k then c.toReal else 0) * f i j (deg - i - j) := by
      rw [Finset.sum_eq_single (a + b + k)]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · have hk : a + b + k - a - b = k := by omega
            simp [hk]
          · intro j _ hne; simp [hne]
          · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
        · intro i _ hne
          refine Finset.sum_eq_zero fun j _ => by simp [hne]
        · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
      · intro deg _ hne
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
        have hi' := Finset.mem_range.mp hi
        have hj' := Finset.mem_range.mp hj
        have hnot : ¬(i = a ∧ j = b ∧ deg - i - j = k) := by intro ⟨h1, h2, h3⟩; omega
        simp [hnot]
      · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
    rw [hdelta, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun deg _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeffAtTriple]
    by_cases he : i = a ∧ j = b ∧ deg - i - j = k
    · rcases he with ⟨h1, h2, h3⟩
      subst h1; subst h2
      rw [h3]
      simp only [Nat.beq_refl, Bool.and_self, ↓reduceIte, and_self, snatAdd_toReal]; ring
    · have hb : (Nat.beq i a && Nat.beq j b && Nat.beq (deg - i - j) k) = false := by
        cases h1 : Nat.beq i a <;> cases h2 : Nat.beq j b <;> cases h3 : Nat.beq (deg - i - j) k <;> simp
        exact he ⟨Nat.beq_eq.mp h1, Nat.beq_eq.mp h2, Nat.beq_eq.mp h3⟩
      simp only [hb, Bool.false_eq_true, ↓reduceIte, he, zero_mul, zero_add]

lemma flatMonoms_deg15 : ∀ t ∈ flatMonoms, t.2.1 + t.2.2.1 + t.2.2.2 ≤ 15 := by
  have hdeg : checkOrbitDeg15 monomOrbitData = true := by decide
  intro t ht
  simp only [flatMonoms, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨⟨c, k1, k2, k3⟩, hmem, ⟨a, b, k⟩, horb, rfl⟩
  simp only [checkOrbitDeg15, List.all_eq_true, Nat.ble_eq, Nat.add_eq] at hdeg
  have h1 := hdeg (c, k1, k2, k3) hmem
  have h2 := orbitTriples_sum_eq k1 k2 k3 (a, b, k) horb
  dsimp only at h1 h2 ⊢; omega

lemma flatMonoms_eval_eq (z0 z1 z2 : ℝ) :
    (flatMonoms.map fun (c, a, b, k) => c.toReal * (z0 ^ 2) ^ a * (z1 ^ 2) ^ b * (z2 ^ 2) ^ k).sum =
      P_monom_scaled z0 z1 z2 := by
  have hgen : ∀ l : List (SNat × Nat × Nat × Nat),
      ((l.flatMap fun (c, k1, k2, k3) => (orbitTriples k1 k2 k3).map fun (a, b, k) => (c, a, b, k)).map
        fun (c, a, b, k) => c.toReal * (z0 ^ 2) ^ a * (z1 ^ 2) ^ b * (z2 ^ 2) ^ k).sum =
      evalMonomList l z0 z1 z2 := by
    intro l
    induction l with
    | nil => simp [evalMonomList]
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [List.flatMap_cons, List.map_append, List.sum_append, evalMonomList, ih]
      congr 1
      have horb : ∀ (o : List (Nat × Nat × Nat)),
          ((o.map fun (a, b, k) => (c, a, b, k)).map
            fun (c, a, b, k) => c.toReal * (z0 ^ 2) ^ a * (z1 ^ 2) ^ b * (z2 ^ 2) ^ k).sum =
          c.toReal * (o.map fun (a, b, k) => (z0 ^ 2) ^ a * (z1 ^ 2) ^ b * (z2 ^ 2) ^ k).sum := by
        intro o
        induction o with
        | nil => simp
        | cons x xs ihx =>
          rcases x with ⟨a, b, k⟩
          simp only [List.map_cons, List.sum_cons, ihx]; ring
      exact horb (orbitTriples k1 k2 k3)
  exact hgen monomOrbitData

/-- Master level-decomposition identity: connects `∑_{d < 16} evalHom2D D (buildChartLevel ...) * v^(D - r*d)`
    directly to `flatMonoms` evaluated at `(L1, L2, L3)` with weight `wt(d)`! -/
theorem sum_buildChartLevel_eq (D Dr r : Nat) (hD : r * 15 ≤ D)
    (L1 L2 L3 : Nat × Nat × Nat) (wt : Nat → Nat)
    {p0 p1 p2 v : ℝ} (hp : p0 + p1 + p2 = 1) :
    (∑ deg ∈ Finset.range 16,
      evalHom2D D (buildChartLevel D r L1 L2 L3 flatMonoms deg (wt deg)) p0 p1 p2 * v ^ (Dr - deg)) =
    (flatMonoms.map fun (c, a, b, k) =>
      c.toReal * ((wt (a + b + k) : ℝ) * v ^ (Dr - (a + b + k)) *
        ((L1.1 : ℝ) * p0 + (L1.2.1 : ℝ) * p1 + (L1.2.2 : ℝ) * p2) ^ (r * a) *
        ((L2.1 : ℝ) * p0 + (L2.2.1 : ℝ) * p1 + (L2.2.2 : ℝ) * p2) ^ (r * b) *
        ((L3.1 : ℝ) * p0 + (L3.2.1 : ℝ) * p1 + (L3.2.2 : ℝ) * p2) ^ (r * k))).sum := by
  rw [← sum_coeffAtTriple_eq (fun a b k =>
      (wt (a + b + k) : ℝ) * v ^ (Dr - (a + b + k)) *
        ((L1.1 : ℝ) * p0 + (L1.2.1 : ℝ) * p1 + (L1.2.2 : ℝ) * p2) ^ (r * a) *
        ((L2.1 : ℝ) * p0 + (L2.2.1 : ℝ) * p1 + (L2.2.2 : ℝ) * p2) ^ (r * b) *
        ((L3.1 : ℝ) * p0 + (L3.2.1 : ℝ) * p1 + (L3.2.2 : ℝ) * p2) ^ (r * k)) flatMonoms flatMonoms_deg15]
  refine Finset.sum_congr rfl fun deg hdeg => ?_
  have hd15 : deg ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdeg)
  have hrd : r * deg ≤ D := le_trans (Nat.mul_le_mul_left r hd15) hD
  unfold buildChartLevel
  have hDeq : r * deg + (D - r * deg) = D := Nat.add_sub_of_le hrd
  conv_lhs => arg 1; rw [← hDeq]
  simp only [Nat.sub_eq, Nat.mul_eq]
  rw [Nat.add_sub_cancel_left, evalHom2D_mulHomLinIter, evalHom2D_scale, evalHom2D_buildHornerA]
  have hp1 : ((1 : Nat) : ℝ) * p0 + ((1 : Nat) : ℝ) * p1 + ((1 : Nat) : ℝ) * p2 = 1 := by
    simp only [Nat.cast_one, one_mul]; exact hp
  rw [hp1, one_pow, one_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' : i ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ deg - i := by have := Finset.mem_range.mp hj; omega
  have hsum : i + j + (deg - i - j) = deg := by omega
  rw [Nat.zero_add, coeffAtTriple_filter deg i j (deg - i - j) hsum flatMonoms, hsum]
  simp only [SNat.toReal]; ring

/-! ### Part 3: 1D Radial Bernstein Lift & Pure GMP-`Nat` Entrywise Upper-Bound Checker -/

/-- Exact 1D radial Bernstein lift: `v^(D - m) = ∑ j ≤ D, (C(m, j) / C(D, j)) * C(D, j) * u^j * v^(D - j)`. -/
lemma radial_bern_lift (D m : Nat) (hm : m ≤ D) {u v : ℝ} (huv : u + v = 1) :
    v ^ (D - m) =
      ∑ j : Fin (D + 1),
        (((Nat.choose m j.val : Nat) : ℝ) / ((Nat.choose D j.val : Nat) : ℝ)) *
          ((Nat.choose D j.val : Nat) : ℝ) * u ^ j.val * v ^ (D - j.val) := by
  have hcancel : ∀ j : Fin (D + 1),
      (((Nat.choose m j.val : Nat) : ℝ) / ((Nat.choose D j.val : Nat) : ℝ)) *
        ((Nat.choose D j.val : Nat) : ℝ) * u ^ j.val * v ^ (D - j.val) =
      ((Nat.choose m j.val : Nat) : ℝ) * u ^ j.val * v ^ (D - j.val) := by
    intro j
    have hpos : (0 : ℝ) < ((Nat.choose D j.val : Nat) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)
    field_simp
  simp_rw [hcancel]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((Nat.choose m j : Nat) : ℝ) * u ^ j * v ^ (D - j))]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))]
  · have hfac : ∀ j ∈ Finset.range (m + 1),
        ((Nat.choose m j : Nat) : ℝ) * u ^ j * v ^ (D - j) =
        v ^ (D - m) * (((Nat.choose m j : Nat) : ℝ) * u ^ j * v ^ (m - j)) := by
      intro j hj
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : D - j = (D - m) + (m - j) := by omega
      rw [hexp, pow_add]; ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    have hbin : ∑ j ∈ Finset.range (m + 1), ((Nat.choose m j : Nat) : ℝ) * u ^ j * v ^ (m - j) = (u + v) ^ m := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hbin, huv, one_pow, mul_one]
  · intro j _ hnm
    have hgt : m < j := by
      by_contra hle; exact hnm (Finset.mem_range.mpr (by omega))
    simp [Nat.choose_eq_zero_of_lt hgt]


/-- O(n²) Pascal-triangle row generator (avoids exponential `Nat.choose` in kernel reduction). -/
def nextPascal : List Nat → List Nat
  | [] => []
  | [_] => [1]
  | a :: b :: rest => Nat.add a b :: nextPascal (b :: rest)

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => 1 :: nextPascal (pascalRow n)

def fastChoose (n k : Nat) : Nat := (pascalRow n).getD k 0

lemma nextPascal_getD : ∀ (row : List Nat) (k : Nat),
    (nextPascal row).getD k 0 =
      if k + 1 < row.length then row.getD k 0 + row.getD (k + 1) 0
      else if k + 1 = row.length then 1 else 0
  | [], k => by simp [nextPascal]
  | [a], 0 => by simp [nextPascal]
  | [a], k + 1 => by simp [nextPascal]
  | a :: b :: rest, 0 => by simp [nextPascal, Nat.add_eq]
  | a :: b :: rest, k + 1 => by
    simp only [nextPascal, List.getD_cons_succ, List.length_cons]
    rw [nextPascal_getD (b :: rest) k]
    simp only [List.length_cons, List.getD_cons_succ]
    split_ifs <;> omega

lemma pascalRow_spec : ∀ (n : Nat),
    (pascalRow n).length = n + 1 ∧ ∀ k, (pascalRow n).getD k 0 = Nat.choose n k
  | 0 => ⟨rfl, fun k => by cases k <;> simp [pascalRow]⟩
  | n + 1 => by
    have ih := pascalRow_spec n
    have hnext_len : ∀ row : List Nat, row ≠ [] → (nextPascal row).length = row.length := by
      intro row
      induction row with
      | nil => intro h; exact absurd rfl h
      | cons a rest ihr =>
        intro _
        cases rest with
        | nil => rfl
        | cons b bs => simp [nextPascal, ihr (List.cons_ne_nil b bs)]
    have hne : pascalRow n ≠ [] := by intro h; rw [h] at ih; simp at ih
    refine ⟨by simp [pascalRow, hnext_len _ hne, ih.1], fun k => ?_⟩
    cases k with
    | zero => simp [pascalRow]
    | succ k' =>
      simp only [pascalRow, List.getD_cons_succ]
      rw [nextPascal_getD, ih.1, ih.2 k', ih.2 (k' + 1)]
      split_ifs with h1 h2
      · exact (Nat.choose_succ_succ n k').symm
      · have hkn : k' = n := by omega
        subst hkn; simp
      · have hgt : n + 1 < k' + 1 := by omega
        exact (Nat.choose_eq_zero_of_lt hgt).symm

lemma fastChoose_eq_choose (n k : Nat) : fastChoose n k = Nat.choose n k :=
  (pascalRow_spec n).2 k

/-- Precomputed literal Pascal triangle for `0 ≤ n ≤ 30` (true O(1) lookup, zero recomputation). -/
def pascalTbl31 : List (List Nat) := [
  [1],
  [1, 1],
  [1, 2, 1],
  [1, 3, 3, 1],
  [1, 4, 6, 4, 1],
  [1, 5, 10, 10, 5, 1],
  [1, 6, 15, 20, 15, 6, 1],
  [1, 7, 21, 35, 35, 21, 7, 1],
  [1, 8, 28, 56, 70, 56, 28, 8, 1],
  [1, 9, 36, 84, 126, 126, 84, 36, 9, 1],
  [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1],
  [1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1],
  [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1],
  [1, 13, 78, 286, 715, 1287, 1716, 1716, 1287, 715, 286, 78, 13, 1],
  [1, 14, 91, 364, 1001, 2002, 3003, 3432, 3003, 2002, 1001, 364, 91, 14, 1],
  [1, 15, 105, 455, 1365, 3003, 5005, 6435, 6435, 5005, 3003, 1365, 455, 105, 15, 1],
  [1, 16, 120, 560, 1820, 4368, 8008, 11440, 12870, 11440, 8008, 4368, 1820, 560, 120, 16, 1],
  [1, 17, 136, 680, 2380, 6188, 12376, 19448, 24310, 24310, 19448, 12376, 6188, 2380, 680, 136, 17, 1],
  [1, 18, 153, 816, 3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824, 18564, 8568, 3060, 816, 153, 18, 1],
  [1, 19, 171, 969, 3876, 11628, 27132, 50388, 75582, 92378, 92378, 75582, 50388, 27132, 11628, 3876, 969, 171, 19, 1],
  [1, 20, 190, 1140, 4845, 15504, 38760, 77520, 125970, 167960, 184756, 167960, 125970, 77520, 38760, 15504, 4845, 1140, 190, 20, 1],
  [1, 21, 210, 1330, 5985, 20349, 54264, 116280, 203490, 293930, 352716, 352716, 293930, 203490, 116280, 54264, 20349, 5985, 1330, 210, 21, 1],
  [1, 22, 231, 1540, 7315, 26334, 74613, 170544, 319770, 497420, 646646, 705432, 646646, 497420, 319770, 170544, 74613, 26334, 7315, 1540, 231, 22, 1],
  [1, 23, 253, 1771, 8855, 33649, 100947, 245157, 490314, 817190, 1144066, 1352078, 1352078, 1144066, 817190, 490314, 245157, 100947, 33649, 8855, 1771, 253, 23, 1],
  [1, 24, 276, 2024, 10626, 42504, 134596, 346104, 735471, 1307504, 1961256, 2496144, 2704156, 2496144, 1961256, 1307504, 735471, 346104, 134596, 42504, 10626, 2024, 276, 24, 1],
  [1, 25, 300, 2300, 12650, 53130, 177100, 480700, 1081575, 2042975, 3268760, 4457400, 5200300, 5200300, 4457400, 3268760, 2042975, 1081575, 480700, 177100, 53130, 12650, 2300, 300, 25, 1],
  [1, 26, 325, 2600, 14950, 65780, 230230, 657800, 1562275, 3124550, 5311735, 7726160, 9657700, 10400600, 9657700, 7726160, 5311735, 3124550, 1562275, 657800, 230230, 65780, 14950, 2600, 325, 26, 1],
  [1, 27, 351, 2925, 17550, 80730, 296010, 888030, 2220075, 4686825, 8436285, 13037895, 17383860, 20058300, 20058300, 17383860, 13037895, 8436285, 4686825, 2220075, 888030, 296010, 80730, 17550, 2925, 351, 27, 1],
  [1, 28, 378, 3276, 20475, 98280, 376740, 1184040, 3108105, 6906900, 13123110, 21474180, 30421755, 37442160, 40116600, 37442160, 30421755, 21474180, 13123110, 6906900, 3108105, 1184040, 376740, 98280, 20475, 3276, 378, 28, 1],
  [1, 29, 406, 3654, 23751, 118755, 475020, 1560780, 4292145, 10015005, 20030010, 34597290, 51895935, 67863915, 77558760, 77558760, 67863915, 51895935, 34597290, 20030010, 10015005, 4292145, 1560780, 475020, 118755, 23751, 3654, 406, 29, 1],
  [1, 30, 435, 4060, 27405, 142506, 593775, 2035800, 5852925, 14307150, 30045015, 54627300, 86493225, 119759850, 145422675, 155117520, 145422675, 119759850, 86493225, 54627300, 30045015, 14307150, 5852925, 2035800, 593775, 142506, 27405, 4060, 435, 30, 1]
]

private theorem pascalTbl31_eq : pascalTbl31 = (List.range 31).map pascalRow := rfl

def choose30 (n k : Nat) : Nat := (pascalTbl31.getD n []).getD k 0

lemma choose30_eq_choose (n k : Nat) (hn : n ≤ 30) : choose30 n k = Nat.choose n k := by
  unfold choose30
  rw [pascalTbl31_eq, List.getD_eq_getElem?_getD (l := List.map pascalRow (List.range 31)), List.getElem?_map,
      List.getElem?_range (by omega), Option.map_some, Option.getD_some]
  exact (pascalRow_spec n).2 k

/-- Compute `∑_{d=0}^{15} levels[d][c][t] * C(r * d, j)` in pure `SNat`. -/
def combineRadialEntry (r c t j : Nat) (levels : List (List (List SNat))) : SNat :=
  let rec go (d : Nat) : List (List (List SNat)) → SNat → SNat
    | [], acc => acc
    | lvl :: rest, acc =>
      let ch := choose30 (Nat.mul r d) j
      if Nat.beq ch 0 then go (Nat.add d 1) rest acc
      else go (Nat.add d 1) rest (snatAdd acc (snatScaleN ch (homGet lvl c t)))
  go 0 levels (SNat.p 0)

/-- Pure GMP-`Nat` entrywise upper-bound check:
    `Snum * combineRadialEntry(c, t, j) ≤ Sden * C(D,c) * C(D-c,t) * C(D,j) * (grid[c][t][j] - bias)`. -/
def checkEntryUpper (Da Dr r bias Snum Sden c t j : Nat)
    (levels : List (List (List SNat))) (grid : List (List (List Nat))) : Bool :=
  let lhs := snatScaleN Snum (combineRadialEntry r c t j levels)
  let mult := Nat.mul Sden (Nat.mul (Nat.mul (choose30 Da c) (choose30 (Nat.sub Da c) t)) (choose30 Dr j))
  let gval := ((grid.getD c []).getD t []).getD j 0
  let rhs := snatScaleN mult (snatSub gval bias)
  -- lhs ≤ rhs iff rhs - lhs ≥ 0 iff match snatAdd rhs (snatNeg lhs) with | p _ => true | m 0 => true | m _ => false
  match snatAdd rhs (snatNeg lhs) with
  | .p _ => true
  | .m 0 => true
  | .m _ => false

/-- Check `checkEntryUpper` for slices `c ∈ [cLo, cHi)`. -/
def checkRootUpperRange (Da Dr r bias Snum Sden cLo cHi : Nat)
    (levels : List (List (List SNat))) (grid : List (List (List Nat))) : Bool :=
  (List.range (Nat.sub cHi cLo)).all fun dc =>
    let c := Nat.add cLo dc
    (List.range (Nat.add (Nat.sub Da c) 1)).all fun t =>
      (List.range (Nat.add Dr 1)).all fun j =>
        checkEntryUpper Da Dr r bias Snum Sden c t j levels grid

lemma combineRadialEntry_toReal (r c t j : Nat) (hr30 : r * 15 ≤ 30) (levels : List (List (List SNat)))
    (hlen : levels.length = 16) :
    (combineRadialEntry r c t j levels).toReal =
      ∑ d ∈ Finset.range 16,
        ((Nat.choose (r * d) j : Nat) : ℝ) * (homGet (levels.getD d []) c t).toReal := by
  have hgo : ∀ (d0 : Nat) (ls : List (List (List SNat))) (acc : SNat), r * (d0 + ls.length) ≤ 30 + r →
      (combineRadialEntry.go r c t j d0 ls acc).toReal =
        acc.toReal + ∑ k ∈ Finset.range ls.length,
          ((Nat.choose (r * (d0 + k)) j : Nat) : ℝ) * (homGet (ls.getD k []) c t).toReal := by
    intro d0 ls
    induction ls generalizing d0 with
    | nil => intro acc _; simp [combineRadialEntry.go]
    | cons lvl rest ih =>
      intro acc hle
      have hrd0 : r * d0 ≤ 30 := by
        simp only [List.length_cons] at hle
        have : r * (d0 + 1) ≤ r * (d0 + (rest.length + 1)) := Nat.mul_le_mul_left r (by omega)
        have : r * (d0 + 1) = r * d0 + r := by ring
        omega
      have hch_eq : choose30 (Nat.mul r d0) j = Nat.choose (r * d0) j := by
        simpa [Nat.mul_eq] using choose30_eq_choose (r * d0) j hrd0
      have hle_next : r * (Nat.add d0 1 + rest.length) ≤ 30 + r := by
        simp only [Nat.add_eq, List.length_cons] at hle ⊢
        have : d0 + 1 + rest.length = d0 + (rest.length + 1) := by omega
        rw [this]; exact hle
      simp only [combineRadialEntry.go, List.length_cons, Finset.sum_range_succ']
      by_cases hch : Nat.beq (choose30 (Nat.mul r d0) j) 0 = true
      · simp only [hch, ↓reduceIte]
        rw [ih (Nat.add d0 1) acc hle_next]
        have hz : Nat.choose (r * d0) j = 0 := by rw [← hch_eq]; exact Nat.beq_eq.mp hch
        simp only [List.getD_cons_zero, hz, Nat.cast_zero, zero_mul, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hidx : Nat.add d0 1 + k = d0 + (k + 1) := by simp [Nat.add_eq]; omega
        simp only [hidx, List.getD_cons_succ]
      · have hchf : Nat.beq (choose30 (Nat.mul r d0) j) 0 = false := by
          cases hc : Nat.beq (choose30 (Nat.mul r d0) j) 0 <;> simp_all
        simp only [hchf, Bool.false_eq_true, ↓reduceIte]
        rw [ih (Nat.add d0 1) _ hle_next, snatAdd_toReal, snatScaleN_toReal, hch_eq]
        simp only [Nat.add_zero, List.getD_cons_zero]
        have htail : ∑ k ∈ Finset.range rest.length,
            ((Nat.choose (r * (Nat.add d0 1 + k)) j : Nat) : ℝ) * (homGet (rest.getD k []) c t).toReal =
            ∑ k ∈ Finset.range rest.length,
            ((Nat.choose (r * (d0 + (k + 1))) j : Nat) : ℝ) * (homGet ((lvl :: rest).getD (k + 1) []) c t).toReal := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hidx : Nat.add d0 1 + k = d0 + (k + 1) := by simp [Nat.add_eq]; omega
          simp only [hidx, List.getD_cons_succ]
        rw [htail]; ring
  unfold combineRadialEntry
  rw [hgo 0 levels (SNat.p 0) (by rw [hlen, Nat.zero_add]; omega), hlen]
  simp [SNat.toReal]

lemma checkEntryUpper_sound (Da Dr r bias Snum Sden c t j : Nat)
    (hDa30 : Da ≤ 30) (hDr30 : Dr ≤ 30) (hrr : r * 15 ≤ 30) (hc : c ≤ Da) (ht : t ≤ Da - c) (hj : j ≤ Dr) (hSden : 0 < Sden)
    (levels : List (List (List SNat))) (hlen : levels.length = 16)
    (grid : List (List (List Nat)))
    (hok : checkEntryUpper Da Dr r bias Snum Sden c t j levels grid = true) :
    ((Snum : ℝ) / (Sden : ℝ)) *
      ((∑ d ∈ Finset.range 16, ((Nat.choose (r * d) j : Nat) : ℝ) * (homGet (levels.getD d []) c t).toReal) /
        (((Nat.choose Da c : Nat) : ℝ) * ((Nat.choose (Da - c) t : Nat) : ℝ) * ((Nat.choose Dr j : Nat) : ℝ))) ≤
      ((((grid.getD c []).getD t []).getD j 0 : Nat) : ℝ) - (bias : ℝ) := by
  unfold checkEntryUpper at hok
  set lhs := snatScaleN Snum (combineRadialEntry r c t j levels)
  set mult := Nat.mul Sden (Nat.mul (Nat.mul (choose30 Da c) (choose30 (Nat.sub Da c) t)) (choose30 Dr j))
  set gval := ((grid.getD c []).getD t []).getD j 0
  set rhs := snatScaleN mult (snatSub gval bias)
  have hdiff_nn : 0 ≤ (snatAdd rhs (snatNeg lhs)).toReal := by
    cases hd : snatAdd rhs (snatNeg lhs) with
    | p a => simp [SNat.toReal]
    | m a =>
      cases a with
      | zero => simp [SNat.toReal]
      | succ a' =>
        change (match snatAdd rhs (snatNeg lhs) with | .p _ => true | .m 0 => true | .m _ => false) = true at hok
        rw [hd] at hok; simp at hok
  rw [snatAdd_toReal, snatNeg_toReal] at hdiff_nn
  have hle : lhs.toReal ≤ rhs.toReal := by linarith
  simp only [lhs, rhs, mult, snatScaleN_toReal, snatSub_toReal, combineRadialEntry_toReal r c t j hrr levels hlen,
    Nat.mul_eq, Nat.sub_eq, choose30_eq_choose Da c hDa30, choose30_eq_choose (Da - c) t (by omega), choose30_eq_choose Dr j hDr30, Nat.cast_mul] at hle
  have hpos1 : (0 : ℝ) < (Sden : ℝ) := by exact_mod_cast hSden
  have hpos2 : (0 : ℝ) < ((Nat.choose Da c : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos hc
  have hpos3 : (0 : ℝ) < ((Nat.choose (Da - c) t : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hpos4 : (0 : ℝ) < ((Nat.choose Dr j : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hdenom_pos : (0 : ℝ) < (Sden : ℝ) * (((Nat.choose Da c : Nat) : ℝ) * ((Nat.choose (Da - c) t : Nat) : ℝ) * ((Nat.choose Dr j : Nat) : ℝ)) := by
    positivity
  rw [div_mul_div_comm, div_le_iff₀ hdenom_pos]
  linarith

lemma checkRootUpperRange_sound (Da Dr r bias Snum Sden cLo cHi : Nat)
    (levels : List (List (List SNat))) (grid : List (List (List Nat)))
    (hok : checkRootUpperRange Da Dr r bias Snum Sden cLo cHi levels grid = true) :
    ∀ c t j, cLo ≤ c → c < cHi → t ≤ Da - c → j ≤ Dr →
      checkEntryUpper Da Dr r bias Snum Sden c t j levels grid = true := by
  intro c t j hlo hhi ht hj
  simp only [checkRootUpperRange, List.all_eq_true, List.mem_range, Nat.sub_eq, Nat.add_eq] at hok
  have h1 := hok (c - cLo) (by omega) t (by omega) j (by omega)
  have heq : cLo + (c - cLo) = c := by omega
  rw [heq] at h1
  exact h1

/-- Master root-grid upper-bound bridge theorem:
    if `checkEntryUpper` passes for all `(c, t, j)` and `GridWF D grid`, then
    `(Snum / Sden) * ∑_{d < 16} evalHom2D D (levels[d]) p0 p1 p2 * v^(D - r*d) ≤ evalB21 D bias grid p0 p1 p2 u v`! -/
private lemma scalar_bern_cancel (A B C S N M X Y Z U V : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    A * Z * (B * X * Y * (S * (M * N / (A * B * C)) * C * U * V)) =
    S * (N * X * Y * Z) * (M / C * C * U * V) := by
  field_simp [hA, hB, hC]

theorem evalB21_ge_of_levels (Da Dr r bias Snum Sden : Nat) (hDa30 : Da ≤ 30) (hDr30 : Dr ≤ 30) (hrr : r * 15 ≤ Dr) (hSden : 0 < Sden)
    (levels : List (List (List SNat))) (hlen : levels.length = 16)
    (grid : List (List (List Nat))) (hwf : GridWF Da Dr grid)
    (hall : ∀ (c : Fin (Da + 1)) (t : Fin (Da - c.val + 1)) (j : Fin (Dr + 1)),
      checkEntryUpper Da Dr r bias Snum Sden c.val t.val j.val levels grid = true)
    {p0 p1 p2 u v : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    ((Snum : ℝ) / (Sden : ℝ)) *
      (∑ d ∈ Finset.range 16, evalHom2D Da (levels.getD d []) p0 p1 p2 * v ^ (Dr - r * d)) ≤
      evalB21 Da Dr bias grid p0 p1 p2 u v := by
  -- Expand LHS into triple sum over (c, t, j)!
  have hLHS :
      ((Snum : ℝ) / (Sden : ℝ)) *
        (∑ d ∈ Finset.range 16, evalHom2D Da (levels.getD d []) p0 p1 p2 * v ^ (Dr - r * d)) =
      ∑ c : Fin (Da + 1), ((Nat.choose Da c.val : Nat) : ℝ) * p2 ^ c.val *
        ∑ t : Fin (Da - c.val + 1), ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) *
          p0 ^ (Da - c.val - t.val) * p1 ^ t.val *
          ∑ j : Fin (Dr + 1),
            (((Snum : ℝ) / (Sden : ℝ)) *
              ((∑ d ∈ Finset.range 16, ((Nat.choose (r * d) j.val : Nat) : ℝ) * (homGet (levels.getD d []) c.val t.val).toReal) /
                (((Nat.choose Da c.val : Nat) : ℝ) * ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * ((Nat.choose Dr j.val : Nat) : ℝ)))) *
              ((Nat.choose Dr j.val : Nat) : ℝ) * u ^ j.val * v ^ (Dr - j.val) := by
    have hinner : ∀ (c : Fin (Da + 1)) (t : Fin (Da - c.val + 1)),
        ((Nat.choose Da c.val : Nat) : ℝ) * p2 ^ c.val *
          (((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * p0 ^ (Da - c.val - t.val) * p1 ^ t.val *
            ∑ j : Fin (Dr + 1),
              (((Snum : ℝ) / (Sden : ℝ)) *
                ((∑ d ∈ Finset.range 16, ((Nat.choose (r * d) j.val : Nat) : ℝ) * (homGet (levels.getD d []) c.val t.val).toReal) /
                  (((Nat.choose Da c.val : Nat) : ℝ) * ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * ((Nat.choose Dr j.val : Nat) : ℝ)))) *
                ((Nat.choose Dr j.val : Nat) : ℝ) * u ^ j.val * v ^ (Dr - j.val)) =
        ((Snum : ℝ) / (Sden : ℝ)) *
          ∑ d ∈ Finset.range 16,
            (homGet (levels.getD d []) c.val t.val).toReal *
              p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val * v ^ (Dr - r * d) := by
      intro c t
      have hc_pos : (0 : ℝ) < ((Nat.choose Da c.val : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp c.isLt)
      have ht_pos : (0 : ℝ) < ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp t.isLt)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hswap : ∀ j : Fin (Dr + 1),
          ((Nat.choose Da c.val : Nat) : ℝ) * p2 ^ c.val *
            (((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * p0 ^ (Da - c.val - t.val) * p1 ^ t.val *
              (((Snum : ℝ) / (Sden : ℝ)) *
                ((∑ d ∈ Finset.range 16, ((Nat.choose (r * d) j.val : Nat) : ℝ) * (homGet (levels.getD d []) c.val t.val).toReal) /
                  (((Nat.choose Da c.val : Nat) : ℝ) * ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * ((Nat.choose Dr j.val : Nat) : ℝ))) *
                ((Nat.choose Dr j.val : Nat) : ℝ) * u ^ j.val * v ^ (Dr - j.val))) =
          ∑ d ∈ Finset.range 16,
            ((Snum : ℝ) / (Sden : ℝ)) *
              ((homGet (levels.getD d []) c.val t.val).toReal * p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val) *
              (((Nat.choose (r * d) j.val : Nat) : ℝ) / ((Nat.choose Dr j.val : Nat) : ℝ) *
                ((Nat.choose Dr j.val : Nat) : ℝ) * u ^ j.val * v ^ (Dr - j.val)) := by
        intro j
        have hj_pos : (0 : ℝ) < ((Nat.choose Dr j.val : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)
        have hdiv : (∑ d ∈ Finset.range 16, ((Nat.choose (r * d) j.val : Nat) : ℝ) * (homGet (levels.getD d []) c.val t.val).toReal) /
              (((Nat.choose Da c.val : Nat) : ℝ) * ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * ((Nat.choose Dr j.val : Nat) : ℝ)) =
            ∑ d ∈ Finset.range 16,
              (((Nat.choose (r * d) j.val : Nat) : ℝ) * (homGet (levels.getD d []) c.val t.val).toReal) /
                (((Nat.choose Da c.val : Nat) : ℝ) * ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * ((Nat.choose Dr j.val : Nat) : ℝ)) := by
          rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by rw [div_eq_mul_inv]
        rw [hdiv, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        have hc_ne : ((Nat.choose Da c.val : Nat) : ℝ) ≠ 0 := ne_of_gt hc_pos
        have ht_ne : ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) ≠ 0 := ne_of_gt ht_pos
        have hj_ne : ((Nat.choose Dr j.val : Nat) : ℝ) ≠ 0 := ne_of_gt hj_pos
        refine Finset.sum_congr rfl fun d _ => ?_
        exact scalar_bern_cancel _ _ _ _ _ _ _ _ _ _ _ hc_ne ht_ne hj_ne
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd15 : d ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hrd : r * d ≤ Dr := le_trans (Nat.mul_le_mul_left r hd15) hrr
      rw [← Finset.mul_sum, ← radial_bern_lift Dr (r * d) hrd huv]
      ring
    have hRHS_eq :
        (∑ c : Fin (Da + 1), ((Nat.choose Da c.val : Nat) : ℝ) * p2 ^ c.val *
          ∑ t : Fin (Da - c.val + 1), ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) *
            p0 ^ (Da - c.val - t.val) * p1 ^ t.val *
            ∑ j : Fin (Dr + 1),
              (((Snum : ℝ) / (Sden : ℝ)) *
                ((∑ d ∈ Finset.range 16, ((Nat.choose (r * d) j.val : Nat) : ℝ) * (homGet (levels.getD d []) c.val t.val).toReal) /
                  (((Nat.choose Da c.val : Nat) : ℝ) * ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * ((Nat.choose Dr j.val : Nat) : ℝ)))) *
                ((Nat.choose Dr j.val : Nat) : ℝ) * u ^ j.val * v ^ (Dr - j.val)) =
        ∑ c : Fin (Da + 1), ∑ t : Fin (Da - c.val + 1), ((Snum : ℝ) / (Sden : ℝ)) *
          ∑ d ∈ Finset.range 16, (homGet (levels.getD d []) c.val t.val).toReal *
            p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val * v ^ (Dr - r * d) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => hinner c t
    rw [hRHS_eq]
    symm
    have h1 :
        (∑ c : Fin (Da + 1), ∑ t : Fin (Da - c.val + 1), ((Snum : ℝ) / (Sden : ℝ)) *
          ∑ d ∈ Finset.range 16, (homGet (levels.getD d []) c.val t.val).toReal *
            p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val * v ^ (Dr - r * d)) =
        ((Snum : ℝ) / (Sden : ℝ)) *
          ∑ d ∈ Finset.range 16, ∑ c : Fin (Da + 1), ∑ t : Fin (Da - c.val + 1),
            (homGet (levels.getD d []) c.val t.val).toReal *
              p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val * v ^ (Dr - r * d) := by
      have hpull : ∀ c : Fin (Da + 1),
          (∑ t : Fin (Da - c.val + 1), ((Snum : ℝ) / (Sden : ℝ)) *
            ∑ d ∈ Finset.range 16, (homGet (levels.getD d []) c.val t.val).toReal *
              p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val * v ^ (Dr - r * d)) =
          ((Snum : ℝ) / (Sden : ℝ)) *
            ∑ t : Fin (Da - c.val + 1), ∑ d ∈ Finset.range 16,
              (homGet (levels.getD d []) c.val t.val).toReal *
                p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val * v ^ (Dr - r * d) :=
        fun c => (Finset.mul_sum ..).symm
      simp_rw [hpull]
      rw [← Finset.mul_sum]
      congr 1
      trans (∑ c : Fin (Da + 1), ∑ d ∈ Finset.range 16, ∑ t : Fin (Da - c.val + 1),
        (homGet (levels.getD d []) c.val t.val).toReal *
          p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val * v ^ (Dr - r * d))
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold evalHom2D
    rw [Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun c => ∑ t : Fin (Da - c + 1),
      (homGet (levels.getD d []) c t.val).toReal * p0 ^ (Da - c - t.val) * p1 ^ t.val * p2 ^ c * v ^ (Dr - r * d))]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      (homGet (levels.getD d []) c t).toReal * p0 ^ (Da - c - t) * p1 ^ t * p2 ^ c * v ^ (Dr - r * d))]
    have hsub : Da - c + 1 = Da + 1 - c := by have := Finset.mem_range.mp hc; omega
    rw [hsub]
  rw [hLHS]
  unfold evalB21
  refine Finset.sum_le_sum fun c _ => ?_
  have hcc : 0 ≤ ((Nat.choose Da c.val : Nat) : ℝ) * p2 ^ c.val := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hcc
  refine Finset.sum_le_sum fun t _ => ?_
  have hct : 0 ≤ ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * p0 ^ (Da - c.val - t.val) * p1 ^ t.val := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hct
  unfold evalB1R
  refine Finset.sum_le_sum fun j _ => ?_
  have hcj : 0 ≤ ((Nat.choose Dr j.val : Nat) : ℝ) * u ^ j.val * v ^ (Dr - j.val) := by positivity
  have hle := checkEntryUpper_sound Da Dr r bias Snum Sden c.val t.val j.val hDa30 hDr30 (le_trans hrr hDr30)
    (Nat.lt_succ_iff.mp c.isLt) (Nat.lt_succ_iff.mp t.isLt) (Nat.lt_succ_iff.mp j.isLt)
    hSden levels hlen grid (hall c t j)
  rw [unbiasRow_getD bias ((grid.getD c.val []).getD t.val []) j.val (by rw [(hwf.2 c).2 t]; exact j.isLt)]
  nlinarith


/-! ## Bounded-radial Bernstein bridge on `t ∈ [961/100, 30]` (`100 * t = 961 * v + 3000 * u`) -/

/-- Exact coefficient of `u^j * v^(n - j)` in `(A * u + B * v)^d * (C * (u + v))^(n - d)`. -/
def radCoeffBounded (A B C n d j : Nat) : Nat :=
  (List.range (Nat.add d 1)).foldl
    (fun acc k =>
      if k ≤ j then
        Nat.add acc
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (choose30 d k) (choose30 (Nat.sub n d) (Nat.sub j k)))
            (Nat.pow A k)) (Nat.pow B (Nat.sub d k))) (Nat.pow C (Nat.sub n d)))
      else acc)
    0

/-- Precomputed literal `16 × 16` table of `radCoeffBounded 3000 961 100 15 d j`. -/
noncomputable def radCoeffOctTbl : List (List Nat) := [
  [1000000000000000000000000000000, 15000000000000000000000000000000, 105000000000000000000000000000000, 455000000000000000000000000000000, 1365000000000000000000000000000000, 3003000000000000000000000000000000, 5005000000000000000000000000000000, 6435000000000000000000000000000000, 6435000000000000000000000000000000, 5005000000000000000000000000000000, 3003000000000000000000000000000000, 1365000000000000000000000000000000, 455000000000000000000000000000000, 105000000000000000000000000000000, 15000000000000000000000000000000, 1000000000000000000000000000000],
  [9610000000000000000000000000000, 164540000000000000000000000000000, 1294510000000000000000000000000000, 6228040000000000000000000000000000, 20539610000000000000000000000000000, 49269220000000000000000000000000000, 88918830000000000000000000000000000, 123071520000000000000000000000000000, 131818830000000000000000000000000000, 109329220000000000000000000000000000, 69679610000000000000000000000000000, 33528040000000000000000000000000000, 11794510000000000000000000000000000, 2864540000000000000000000000000000, 429610000000000000000000000000000, 30000000000000000000000000000000],
  [92352100000000000000000000000000, 1777177300000000000000000000000000, 15599263800000000000000000000000000, 83087500600000000000000000000000000, 301139351500000000000000000000000000, 788526152700000000000000000000000000, 1544060403600000000000000000000000000, 2306221803600000000000000000000000000, 2652702752700000000000000000000000000, 2352515951500000000000000000000000000, 1596981700600000000000000000000000000, 815611063800000000000000000000000000, 303575377300000000000000000000000000, 77788152100000000000000000000000000, 12276600000000000000000000000000000, 900000000000000000000000000000000],
  [887503681000000000000000000000000, 18961733172000000000000000000000000, 184262510946000000000000000000000000, 1082186283820000000000000000000000000, 4304387902095000000000000000000000000, 12307528970352000000000000000000000000, 26186676089244000000000000000000000000, 42297927551352000000000000000000000000, 52381200010095000000000000000000000000, 49807560864820000000000000000000000000, 36114911822946000000000000000000000000, 19632561518172000000000000000000000000, 7753129771681000000000000000000000000, 2101675689000000000000000000000000000, 349947000000000000000000000000000000, 27000000000000000000000000000000000],
  [8528910374410000000000000000000000, 200318455838510000000000000000000000, 2139296269512550000000000000000000000, 13788389246377650000000000000000000000, 60042367007355300000000000000000000000, 187364623460577420000000000000000000000, 433515202867617420000000000000000000000, 758568163578195300000000000000000000000, 1013752995059377650000000000000000000000, 1036333665154392550000000000000000000000, 804957463408718510000000000000000000000, 467158807469294410000000000000000000000, 196325615181720000000000000000000000000, 56465381340000000000000000000000000000, 9947880000000000000000000000000000000, 810000000000000000000000000000000000],
  [81962828698080100000000000000000000, 2098964843142301000000000000000000000, 24469225982028604500000000000000000000, 172216082761037112000000000000000000000, 818442741570976821000000000000000000000, 2783402300105831185200000000000000000000, 7003617503269294821000000000000000000000, 13291678634745684612000000000000000000000, 19207532555120793604500000000000000000000, 21164223818794248301000000000000000000000, 17661427359195313080100000000000000000000, 10976692682846161500000000000000000000000, 4924760703129000000000000000000000000000, 1507640067000000000000000000000000000000, 281920500000000000000000000000000000000, 24300000000000000000000000000000000000],
  [787662783788549761000000000000000000, 21842274219751365849000000000000000000, 276275932761812553396000000000000000000, 2112797402032612227924000000000000000000, 10918919827295588381886000000000000000000, 40382858523850753937886000000000000000000, 110423974685742104847924000000000000000000, 227417582092242768903396000000000000000000, 355917164804838595995849000000000000000000, 423697002747397938311761000000000000000000, 380956028738296469418000000000000000000000, 254372808719714535000000000000000000000000, 122254922122740000000000000000000000000000, 39976320015000000000000000000000000000000, 7962138000000000000000000000000000000000, 729000000000000000000000000000000000000],
  [7569439352207963203210000000000000000, 225964699413259155435680000000000000000, 3084315241020300458169880000000000000000, 25507945775367479654059760000000000000000, 142806795825921491533584700000000000000000, 572840069407151905266079760000000000000000, 1699820083038352340459049880000000000000000, 3798382121440363814140305680000000000000000, 6444509295101418160481683210000000000000000, 8304733845446233906569810000000000000000000, 8067163673150733313890000000000000000000000, 5806039880794617450000000000000000000000000, 3000014182396350000000000000000000000000000, 1051805916630000000000000000000000000000000, 223999830000000000000000000000000000000000, 21870000000000000000000000000000000000000],
  [72742312174718526382848100000000000000, 2325861629752940853450336700000000000000, 34093348818849921212632610100000000000000, 303567467313040572007978083500000000000000, 1834044213835089351251563683500000000000000, 7955152727945285204363003810100000000000000, 25565320352267837945430858336700000000000000, 61931734325924628522228975648100000000000000, 113951463643210914424209170400000000000000000, 159192307464569938232377200000000000000000000, 167475150797795626111200000000000000000000000, 130335802651162647000000000000000000000000000, 72675530065504800000000000000000000000000000, 27432750265200000000000000000000000000000000, 6274065600000000000000000000000000000000000, 656100000000000000000000000000000000000000],
  [699053619999045038539170241000000000000, 23834746007168272354604008446000000000000, 373578185034567696102305475615000000000000, 3566505640409249837273342209820000000000000, 23165683273937175988493527293615000000000000, 108304660856669695362981849826446000000000000, 376032649566982783423498813092241000000000000, 986090927873188035038047392987000000000000000, 1966934667515807708245472004000000000000000000, 2981447316515036830893948000000000000000000000, 3403758106588877283006000000000000000000000000, 2873023480822664538000000000000000000000000000, 1735462442641716000000000000000000000000000000, 708432189372000000000000000000000000000000000, 174844089000000000000000000000000000000000000, 19683000000000000000000000000000000000000000],
  [6717905288190822820361426016010000000000, 243305612440667625663558202380050000000000, 4061823125956576104517717671660100000000000, 41419641629413345714748265233160100000000000, 288197743845400410652874798353080050000000000, 1447580545205310641440186597287516010000000000, 5415233042833484768149092491322300000000000000, 15342080261037335751271507348050000000000000000, 33142889729985217376108900400000000000000000000, 54516859007198517816146100000000000000000000000, 67636675892571697800360000000000000000000000000, 62085822955800426900000000000000000000000000000, 40782675542666400000000000000000000000000000000, 18089231076450000000000000000000000000000000000, 4843986300000000000000000000000000000000000000, 590490000000000000000000000000000000000000000],
  [64559069819513807303673304013856100000000, 2475145024381026759933963801338724400000000, 43858143589281698374388049094716336600000000, 476039306248077837079874309945755224400000000, 3536130260988620480736700459222147056100000000, 19021051093796427103089736691303283300000000000, 76446754803992680762028640068929500000000000000, 233447627789580658852163320285500000000000000000, 545317950346697352670388433000000000000000000000, 972875756612036924826042600000000000000000000000, 1312618468931532625519800000000000000000000000000, 1313126566450860411000000000000000000000000000000, 941369634188176500000000000000000000000000000000, 455948142736500000000000000000000000000000000000, 133279497900000000000000000000000000000000000000, 17714700000000000000000000000000000000000000000],
  [620412660965527688188300451573157121000000, 25102503117921553693887290799707667363000000, 470628607506506370482000775040678059363000000, 5419853433215972595087232816379519745121000000, 42843537562327005337188687895117970196000000000, 246032671278715273545604695484970994000000000000, 1059252175201547201670182636316540000000000000000, 3477582171976103352759966073695000000000000000000, 8766352164543077971967366376000000000000000000000, 16942522366899517455722556000000000000000000000000, 24858013817893618820304000000000000000000000000000, 27139686553645128495000000000000000000000000000000, 21300672624429060000000000000000000000000000000000, 11322078052914000000000000000000000000000000000000, 3637182204000000000000000000000000000000000000000, 531441000000000000000000000000000000000000000000],
  [5962165671878721083489567339618039932810000, 253885269120313240560416310792767357055620000, 5021930742554859590588229861339378814312810000, 61181718975845828162660100755288147717190000000, 513140279994595870980340174408181138220000000000, 3136539817863668067908581586055929220000000000000, 14423853724184658746510014413495150000000000000000, 50773276204552110523618738644210000000000000000000, 137798833255989969369786634440000000000000000000000, 288009371626206732538728120000000000000000000000000, 459151812170736467996070000000000000000000000000000, 547400990146601781450000000000000000000000000000000, 471489070383515340000000000000000000000000000000000, 276336278437860000000000000000000000000000000000000, 98279384130000000000000000000000000000000000000000, 15943230000000000000000000000000000000000000000000],
  [57296412106754509612334742133729363754304100, 2561405994295817364677953024773306135534504100, 53315906515265780517687425266481144981680200000, 685298335119258415843123038832019319009900000000, 6081431324904182749157749059889245850800000000000, 39454924724603543512853925214353668100000000000000, 193254504100721069078364760881012600000000000000000, 727392291950564475448911749894700000000000000000000, 2120052781776062445903299966400000000000000000000000, 4781682277231483334887476300000000000000000000000000, 8271047786515496098716600000000000000000000000000000, 10764030093915441060900000000000000000000000000000000, 10189009576868194800000000000000000000000000000000000, 6611254170425100000000000000000000000000000000000000, 2623299064200000000000000000000000000000000000000000, 478296900000000000000000000000000000000000000000000],
  [550618520345910837374536871905139185678862401, 25783385448039529325550633960178213689436845000, 563424655992539142389764113593904773650545000000, 7621769539961507649393271047576235231485000000000, 71379735545945441045306388582919996965000000000000, 490225030804620094587952304523696129000000000000000, 2550598495341415684640750803973445000000000000000000, 10237276553325140996774233938945000000000000000000000, 31958199438059753371823831235000000000000000000000000, 77595350699416674853543815000000000000000000000000000, 145339886845941742701747000000000000000000000000000000, 206233875952050528855000000000000000000000000000000000, 214603408899116055000000000000000000000000000000000000, 154601030984715000000000000000000000000000000000000000, 68946498135000000000000000000000000000000000000000000, 14348907000000000000000000000000000000000000000000000]
]

private theorem radCoeffOctTbl_eq :
    radCoeffOctTbl = (List.range 16).map (fun d => (List.range 16).map (radCoeffBounded 3000 961 100 15 d)) := by
  rfl

/-- O(1) lookup of `radCoeffBounded 3000 961 100 15 d j`. -/
noncomputable def radCoeffOct (d j : Nat) : Nat := (radCoeffOctTbl.getD d []).getD j 0

lemma radCoeffOct_eq (d j : Nat) (hd : d ≤ 15) (hj : j ≤ 15) :
    radCoeffOct d j = radCoeffBounded 3000 961 100 15 d j := by
  unfold radCoeffOct
  rw [radCoeffOctTbl_eq,
      List.getD_eq_getElem?_getD (l := List.map (fun d => List.map (radCoeffBounded 3000 961 100 15 d) (List.range 16)) (List.range 16)),
      List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD (l := List.map (radCoeffBounded 3000 961 100 15 d) (List.range 16)),
      List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some]

private lemma foldl_add_range (f : Nat → Nat) : ∀ (m acc : Nat),
    (List.range m).foldl (fun a k => Nat.add a (f k)) acc = acc + ∑ k ∈ Finset.range m, f k
  | 0, acc => by simp
  | m + 1, acc => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_add_range f m acc, Finset.sum_range_succ, Nat.add_eq]
    omega

lemma radCoeffBounded_eq_sum (A B C n d j : Nat) (hn : n ≤ 30) (hd : d ≤ n) :
    (radCoeffBounded A B C n d j : ℝ) =
      ∑ k ∈ Finset.range (d + 1),
        if k ≤ j then
          ((Nat.choose d k * Nat.choose (n - d) (j - k) * A ^ k * B ^ (d - k) * C ^ (n - d) : Nat) : ℝ)
        else 0 := by
  unfold radCoeffBounded
  let f : Nat → Nat := fun k =>
    if k ≤ j then
      Nat.mul (Nat.mul (Nat.mul (Nat.mul (choose30 d k) (choose30 (Nat.sub n d) (Nat.sub j k)))
        (Nat.pow A k)) (Nat.pow B (Nat.sub d k))) (Nat.pow C (Nat.sub n d))
    else 0
  have hfold : (List.range (Nat.add d 1)).foldl
      (fun acc k =>
        if k ≤ j then
          Nat.add acc
            (Nat.mul (Nat.mul (Nat.mul (Nat.mul (choose30 d k) (choose30 (Nat.sub n d) (Nat.sub j k)))
              (Nat.pow A k)) (Nat.pow B (Nat.sub d k))) (Nat.pow C (Nat.sub n d)))
        else acc) 0 =
      (List.range (d + 1)).foldl (fun acc k => Nat.add acc (f k)) 0 := by
    rw [Nat.add_eq]
    congr 1
    funext acc k
    dsimp only [f]
    split_ifs <;> simp [Nat.add_eq]
  rw [hfold, foldl_add_range f (d + 1) 0, Nat.zero_add, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [f]
  split_ifs with hkj
  · simp only [Nat.mul_eq, Nat.sub_eq, Nat.pow_eq,
      choose30_eq_choose d k (by omega), choose30_eq_choose (n - d) (j - k) (by omega)]
  · simp

lemma radial_bern_bounded (A B C n d : Nat) (hn : n ≤ 30) (hd : d ≤ n) {u v : ℝ} (huv : u + v = 1) :
    ((A : ℝ) * u + (B : ℝ) * v) ^ d * (C : ℝ) ^ (n - d) =
      ∑ j : Fin (n + 1), ((radCoeffBounded A B C n d j.val : Nat) : ℝ) * u ^ j.val * v ^ (n - j.val) := by
  have h1 : ((A : ℝ) * u + (B : ℝ) * v) ^ d * (C : ℝ) ^ (n - d) =
      ((A : ℝ) * u + (B : ℝ) * v) ^ d * ((u + v) ^ (n - d) * (C : ℝ) ^ (n - d)) := by
    rw [huv, one_pow, one_mul]
  rw [h1, add_pow, add_pow]
  rw [Finset.sum_mul, Finset.sum_mul]
  have hL :
      (∑ k ∈ Finset.range (d + 1),
        ((A : ℝ) * u) ^ k * ((B : ℝ) * v) ^ (d - k) * (Nat.choose d k : ℝ) *
          (∑ m ∈ Finset.range (n - d + 1), u ^ m * v ^ (n - d - m) * (Nat.choose (n - d) m : ℝ) *
            (C : ℝ) ^ (n - d))) =
      ∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (n - d + 1),
        ((Nat.choose d k * Nat.choose (n - d) m * A ^ k * B ^ (d - k) * C ^ (n - d) : Nat) : ℝ) *
          u ^ (k + m) * v ^ (n - (k + m)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmnd : m ≤ n - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hexp : (d - k) + (n - d - m) = n - (k + m) := by omega
    simp only [Nat.cast_mul, Nat.cast_pow, mul_pow]
    rw [← hexp, pow_add, pow_add]
    ring
  rw [hL]
  have hR :
      (∑ j : Fin (n + 1), ((radCoeffBounded A B C n d j.val : Nat) : ℝ) * u ^ j.val * v ^ (n - j.val)) =
      ∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (n + 1),
        (if k ≤ j then
          ((Nat.choose d k * Nat.choose (n - d) (j - k) * A ^ k * B ^ (d - k) * C ^ (n - d) : Nat) : ℝ)
        else 0) * u ^ j * v ^ (n - j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((radCoeffBounded A B C n d j : Nat) : ℝ) * u ^ j * v ^ (n - j))]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        ((radCoeffBounded A B C n d j : Nat) : ℝ) * u ^ j * v ^ (n - j) =
        ∑ k ∈ Finset.range (d + 1),
          (if k ≤ j then
            ((Nat.choose d k * Nat.choose (n - d) (j - k) * A ^ k * B ^ (d - k) * C ^ (n - d) : Nat) : ℝ)
          else 0) * u ^ j * v ^ (n - j) := by
      intro j _
      rw [radCoeffBounded_eq_sum A B C n d j hn hd, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  rw [hR]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : Finset.image (fun m => k + m) (Finset.range (n - d + 1)) ⊆ Finset.range (n + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
    simp only [Finset.mem_range] at hm ⊢
    omega
  symm
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hkm : k ≤ k + m := Nat.le_add_right k m
    simp [hkm]
  · intro j _ hnot
    split_ifs with hkj
    · have hgt : n - d < j - k := by
        by_contra hle
        push Not at hle
        apply hnot
        exact Finset.mem_image.mpr ⟨j - k, Finset.mem_range.mpr (by omega), by omega⟩
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
    · simp

/-- Compute `∑_{d=0}^{15} levels[d][c][t] * radCoeffOct d j` in pure `SNat`. -/
noncomputable def combineRadialEntryOct (c t j : Nat) (levels : List (List (List SNat))) : SNat :=
  let rec go (d : Nat) : List (List (List SNat)) → SNat → SNat
    | [], acc => acc
    | lvl :: rest, acc =>
      let ch := radCoeffOct d j
      if Nat.beq ch 0 then go (Nat.add d 1) rest acc
      else go (Nat.add d 1) rest (snatAdd acc (snatScaleN ch (homGet lvl c t)))
  go 0 levels (SNat.p 0)

/-- Entrywise upper-bound check for the bounded-radial Octahedron chart. -/
noncomputable def checkEntryUpperOct (Da bias Snum Sden c t j : Nat)
    (levels : List (List (List SNat))) (grid : List (List (List Nat))) : Bool :=
  let lhs := snatScaleN Snum (combineRadialEntryOct c t j levels)
  let mult := Nat.mul Sden (Nat.mul (Nat.mul (choose30 Da c) (choose30 (Nat.sub Da c) t)) (choose30 15 j))
  let gval := ((grid.getD c []).getD t []).getD j 0
  let rhs := snatScaleN mult (snatSub gval bias)
  match snatAdd rhs (snatNeg lhs) with
  | .p _ => true
  | .m 0 => true
  | .m _ => false

/-- Check `checkEntryUpperOct` for slices `c ∈ [cLo, cHi)`. -/
noncomputable def checkRootUpperRangeOct (Da bias Snum Sden cLo cHi : Nat)
    (levels : List (List (List SNat))) (grid : List (List (List Nat))) : Bool :=
  (List.range (Nat.sub cHi cLo)).all fun dc =>
    let c := Nat.add cLo dc
    (List.range (Nat.add (Nat.sub Da c) 1)).all fun t =>
      (List.range 16).all fun j =>
        checkEntryUpperOct Da bias Snum Sden c t j levels grid

lemma combineRadialEntryOct_toReal (c t j : Nat) (hj : j ≤ 15) (levels : List (List (List SNat)))
    (hlen : levels.length = 16) :
    (combineRadialEntryOct c t j levels).toReal =
      ∑ d ∈ Finset.range 16,
        ((radCoeffBounded 3000 961 100 15 d j : Nat) : ℝ) * (homGet (levels.getD d []) c t).toReal := by
  have hgo : ∀ (d0 : Nat) (ls : List (List (List SNat))) (acc : SNat), d0 + ls.length ≤ 16 →
      (combineRadialEntryOct.go c t j d0 ls acc).toReal =
        acc.toReal + ∑ k ∈ Finset.range ls.length,
          ((radCoeffBounded 3000 961 100 15 (d0 + k) j : Nat) : ℝ) * (homGet (ls.getD k []) c t).toReal := by
    intro d0 ls
    induction ls generalizing d0 with
    | nil => intro acc _; simp [combineRadialEntryOct.go]
    | cons lvl rest ih =>
      intro acc hle
      have hd0 : d0 ≤ 15 := by simp at hle; omega
      have hrc : radCoeffOct d0 j = radCoeffBounded 3000 961 100 15 d0 j := radCoeffOct_eq d0 j hd0 hj
      unfold combineRadialEntryOct.go
      dsimp only
      split_ifs with hzero
      · have hch0 : radCoeffBounded 3000 961 100 15 d0 j = 0 := by rw [← hrc]; exact Nat.eq_of_beq_eq_true hzero
        rw [ih (Nat.add d0 1) acc (by simp [Nat.add_eq] at hle ⊢; omega)]
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [hch0, Nat.cast_zero, zero_mul, add_zero, List.getD_cons_zero]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hidx : Nat.add d0 1 + k = d0 + (k + 1) := by simp [Nat.add_eq]; omega
        simp only [hidx, List.getD_cons_succ]
      · rw [ih (Nat.add d0 1) _ (by simp [Nat.add_eq] at hle ⊢; omega),
            snatAdd_toReal, snatScaleN_toReal, hrc]
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [Nat.add_zero, List.getD_cons_zero]
        have htail :
            (∑ k ∈ Finset.range rest.length,
              ((radCoeffBounded 3000 961 100 15 (Nat.add d0 1 + k) j : Nat) : ℝ) *
                (homGet (rest.getD k []) c t).toReal) =
            ∑ k ∈ Finset.range rest.length,
              ((radCoeffBounded 3000 961 100 15 (d0 + (k + 1)) j : Nat) : ℝ) *
                (homGet ((lvl :: rest).getD (k + 1) []) c t).toReal := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hidx : Nat.add d0 1 + k = d0 + (k + 1) := by simp [Nat.add_eq]; omega
          simp only [hidx, List.getD_cons_succ]
        rw [htail]; ring
  unfold combineRadialEntryOct
  rw [hgo 0 levels (SNat.p 0) (by rw [hlen]), hlen]
  simp [SNat.toReal]

lemma checkEntryUpperOct_sound (Da bias Snum Sden c t j : Nat)
    (hDa30 : Da ≤ 30) (hc : c ≤ Da) (ht : t ≤ Da - c) (hj : j ≤ 15) (hSden : 0 < Sden)
    (levels : List (List (List SNat))) (hlen : levels.length = 16)
    (grid : List (List (List Nat)))
    (hok : checkEntryUpperOct Da bias Snum Sden c t j levels grid = true) :
    ((Snum : ℝ) / (Sden : ℝ)) *
      ((∑ d ∈ Finset.range 16,
          ((radCoeffBounded 3000 961 100 15 d j : Nat) : ℝ) * (homGet (levels.getD d []) c t).toReal) /
        (((Nat.choose Da c : Nat) : ℝ) * ((Nat.choose (Da - c) t : Nat) : ℝ) * ((Nat.choose 15 j : Nat) : ℝ))) ≤
      ((((grid.getD c []).getD t []).getD j 0 : Nat) : ℝ) - (bias : ℝ) := by
  unfold checkEntryUpperOct at hok
  set lhs := snatScaleN Snum (combineRadialEntryOct c t j levels)
  set mult := Nat.mul Sden (Nat.mul (Nat.mul (choose30 Da c) (choose30 (Nat.sub Da c) t)) (choose30 15 j))
  set gval := ((grid.getD c []).getD t []).getD j 0
  set rhs := snatScaleN mult (snatSub gval bias)
  have hdiff_nn : 0 ≤ (snatAdd rhs (snatNeg lhs)).toReal := by
    cases hd : snatAdd rhs (snatNeg lhs) with
    | p a => simp [SNat.toReal]
    | m a =>
      cases a with
      | zero => simp [SNat.toReal]
      | succ a' =>
        change (match snatAdd rhs (snatNeg lhs) with | .p _ => true | .m 0 => true | .m _ => false) = true at hok
        rw [hd] at hok; simp at hok
  rw [snatAdd_toReal, snatNeg_toReal] at hdiff_nn
  have hle : lhs.toReal ≤ rhs.toReal := by linarith
  simp only [lhs, rhs, mult, snatScaleN_toReal, snatSub_toReal,
    combineRadialEntryOct_toReal c t j hj levels hlen,
    Nat.mul_eq, Nat.sub_eq, choose30_eq_choose Da c hDa30,
    choose30_eq_choose (Da - c) t (by omega), choose30_eq_choose 15 j (by omega), Nat.cast_mul] at hle
  have hpos1 : (0 : ℝ) < (Sden : ℝ) := by exact_mod_cast hSden
  have hpos2 : (0 : ℝ) < ((Nat.choose Da c : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos hc
  have hpos3 : (0 : ℝ) < ((Nat.choose (Da - c) t : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hpos4 : (0 : ℝ) < ((Nat.choose 15 j : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hdenom_pos : (0 : ℝ) < (Sden : ℝ) * (((Nat.choose Da c : Nat) : ℝ) * ((Nat.choose (Da - c) t : Nat) : ℝ) * ((Nat.choose 15 j : Nat) : ℝ)) := by
    positivity
  rw [div_mul_div_comm, div_le_iff₀ hdenom_pos]
  linarith

lemma checkRootUpperRangeOct_sound (Da bias Snum Sden cLo cHi : Nat)
    (levels : List (List (List SNat))) (grid : List (List (List Nat)))
    (hok : checkRootUpperRangeOct Da bias Snum Sden cLo cHi levels grid = true) :
    ∀ c t j, cLo ≤ c → c < cHi → t ≤ Da - c → j ≤ 15 →
      checkEntryUpperOct Da bias Snum Sden c t j levels grid = true := by
  intro c t j hlo hhi ht hj
  simp only [checkRootUpperRangeOct, List.all_eq_true, List.mem_range, Nat.sub_eq, Nat.add_eq] at hok
  have h1 := hok (c - cLo) (by omega) t (by omega) j (by omega)
  have heq : cLo + (c - cLo) = c := by omega
  rw [heq] at h1
  exact h1

private lemma scalar_bern_cancel_direct (A B C S N M X Y Z U V : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    A * Z * (B * X * Y * (S * (M * N / (A * B * C)) * C * U * V)) =
    S * (N * X * Y * Z) * (M * U * V) := by
  field_simp [hA, hB, hC]

/-- Master bounded-radial root-grid bridge theorem for Octahedron (`t ∈ [961/100, 30]`). -/
theorem evalB21_ge_of_levels_bounded (Da bias Snum Sden : Nat) (hDa30 : Da ≤ 30) (hSden : 0 < Sden)
    (levels : List (List (List SNat))) (hlen : levels.length = 16)
    (grid : List (List (List Nat))) (hwf : GridWF Da 15 grid)
    (hall : ∀ (c : Fin (Da + 1)) (t : Fin (Da - c.val + 1)) (j : Fin 16),
      checkEntryUpperOct Da bias Snum Sden c.val t.val j.val levels grid = true)
    {p0 p1 p2 u v : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    ((Snum : ℝ) / (Sden : ℝ)) *
      (∑ d ∈ Finset.range 16,
        evalHom2D Da (levels.getD d []) p0 p1 p2 * (3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d)) ≤
      evalB21 Da 15 bias grid p0 p1 p2 u v := by
  have hLHS :
      ((Snum : ℝ) / (Sden : ℝ)) *
        (∑ d ∈ Finset.range 16,
          evalHom2D Da (levels.getD d []) p0 p1 p2 * (3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d)) =
      ∑ c : Fin (Da + 1), ((Nat.choose Da c.val : Nat) : ℝ) * p2 ^ c.val *
        ∑ t : Fin (Da - c.val + 1), ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) *
          p0 ^ (Da - c.val - t.val) * p1 ^ t.val *
          ∑ j : Fin 16,
            (((Snum : ℝ) / (Sden : ℝ)) *
              ((∑ d ∈ Finset.range 16,
                  ((radCoeffBounded 3000 961 100 15 d j.val : Nat) : ℝ) * (homGet (levels.getD d []) c.val t.val).toReal) /
                (((Nat.choose Da c.val : Nat) : ℝ) * ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * ((Nat.choose 15 j.val : Nat) : ℝ)))) *
              ((Nat.choose 15 j.val : Nat) : ℝ) * u ^ j.val * v ^ (15 - j.val) := by
    have hinner : ∀ (c : Fin (Da + 1)) (t : Fin (Da - c.val + 1)),
        ((Nat.choose Da c.val : Nat) : ℝ) * p2 ^ c.val *
          (((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * p0 ^ (Da - c.val - t.val) * p1 ^ t.val *
            ∑ j : Fin 16,
              (((Snum : ℝ) / (Sden : ℝ)) *
                ((∑ d ∈ Finset.range 16,
                    ((radCoeffBounded 3000 961 100 15 d j.val : Nat) : ℝ) * (homGet (levels.getD d []) c.val t.val).toReal) /
                  (((Nat.choose Da c.val : Nat) : ℝ) * ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * ((Nat.choose 15 j.val : Nat) : ℝ)))) *
                ((Nat.choose 15 j.val : Nat) : ℝ) * u ^ j.val * v ^ (15 - j.val)) =
        ((Snum : ℝ) / (Sden : ℝ)) *
          ∑ d ∈ Finset.range 16, (homGet (levels.getD d []) c.val t.val).toReal *
            p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val *
            ((3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d)) := by
      intro c t
      have hc_pos : (0 : ℝ) < ((Nat.choose Da c.val : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp c.isLt)
      have ht_pos : (0 : ℝ) < ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp t.isLt)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hswap : ∀ j : Fin 16,
          ((Nat.choose Da c.val : Nat) : ℝ) * p2 ^ c.val *
            (((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * p0 ^ (Da - c.val - t.val) * p1 ^ t.val *
              ((((Snum : ℝ) / (Sden : ℝ)) *
                ((∑ d ∈ Finset.range 16,
                    ((radCoeffBounded 3000 961 100 15 d j.val : Nat) : ℝ) * (homGet (levels.getD d []) c.val t.val).toReal) /
                  (((Nat.choose Da c.val : Nat) : ℝ) * ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * ((Nat.choose 15 j.val : Nat) : ℝ)))) *
                ((Nat.choose 15 j.val : Nat) : ℝ) * u ^ j.val * v ^ (15 - j.val))) =
          ∑ d ∈ Finset.range 16, ((Snum : ℝ) / (Sden : ℝ)) *
            ((homGet (levels.getD d []) c.val t.val).toReal * p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val) *
            (((radCoeffBounded 3000 961 100 15 d j.val : Nat) : ℝ) * u ^ j.val * v ^ (15 - j.val)) := by
        intro j
        have hj_pos : (0 : ℝ) < ((Nat.choose 15 j.val : Nat) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
            Finset.mul_sum, Finset.mul_sum]
        have hc_ne : ((Nat.choose Da c.val : Nat) : ℝ) ≠ 0 := ne_of_gt hc_pos
        have ht_ne : ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) ≠ 0 := ne_of_gt ht_pos
        have hj_ne : ((Nat.choose 15 j.val : Nat) : ℝ) ≠ 0 := ne_of_gt hj_pos
        refine Finset.sum_congr rfl fun d _ => ?_
        exact scalar_bern_cancel_direct _ _ _ _ _ _ _ _ _ _ _ hc_ne ht_ne hj_ne
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd15 : d ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [← Finset.mul_sum]
      have hrb := radial_bern_bounded 3000 961 100 15 d (by omega) hd15 huv
      simp only [Nat.cast_ofNat] at hrb
      rw [← hrb]
      ring
    have hRHS_eq :
        (∑ c : Fin (Da + 1), ((Nat.choose Da c.val : Nat) : ℝ) * p2 ^ c.val *
          ∑ t : Fin (Da - c.val + 1), ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) *
            p0 ^ (Da - c.val - t.val) * p1 ^ t.val *
            ∑ j : Fin 16,
              (((Snum : ℝ) / (Sden : ℝ)) *
                ((∑ d ∈ Finset.range 16,
                    ((radCoeffBounded 3000 961 100 15 d j.val : Nat) : ℝ) * (homGet (levels.getD d []) c.val t.val).toReal) /
                  (((Nat.choose Da c.val : Nat) : ℝ) * ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * ((Nat.choose 15 j.val : Nat) : ℝ)))) *
                ((Nat.choose 15 j.val : Nat) : ℝ) * u ^ j.val * v ^ (15 - j.val)) =
        ∑ c : Fin (Da + 1), ∑ t : Fin (Da - c.val + 1), ((Snum : ℝ) / (Sden : ℝ)) *
          ∑ d ∈ Finset.range 16, (homGet (levels.getD d []) c.val t.val).toReal *
            p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val *
            ((3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => hinner c t
    rw [hRHS_eq]
    symm
    have h1 :
        (∑ c : Fin (Da + 1), ∑ t : Fin (Da - c.val + 1), ((Snum : ℝ) / (Sden : ℝ)) *
          ∑ d ∈ Finset.range 16, (homGet (levels.getD d []) c.val t.val).toReal *
            p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val *
            ((3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d))) =
        ((Snum : ℝ) / (Sden : ℝ)) *
          ∑ d ∈ Finset.range 16, ∑ c : Fin (Da + 1), ∑ t : Fin (Da - c.val + 1),
            (homGet (levels.getD d []) c.val t.val).toReal *
              p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val *
              ((3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d)) := by
      have hpull : ∀ c : Fin (Da + 1),
          (∑ t : Fin (Da - c.val + 1), ((Snum : ℝ) / (Sden : ℝ)) *
            ∑ d ∈ Finset.range 16, (homGet (levels.getD d []) c.val t.val).toReal *
              p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val *
              ((3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d))) =
          ((Snum : ℝ) / (Sden : ℝ)) *
            ∑ t : Fin (Da - c.val + 1), ∑ d ∈ Finset.range 16,
              (homGet (levels.getD d []) c.val t.val).toReal *
                p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val *
                ((3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d)) :=
        fun c => (Finset.mul_sum ..).symm
      simp_rw [hpull]
      rw [← Finset.mul_sum]
      congr 1
      trans (∑ c : Fin (Da + 1), ∑ d ∈ Finset.range 16, ∑ t : Fin (Da - c.val + 1),
        (homGet (levels.getD d []) c.val t.val).toReal *
          p0 ^ (Da - c.val - t.val) * p1 ^ t.val * p2 ^ c.val *
          ((3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d)))
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold evalHom2D
    have hassoc :
        (∑ c ∈ Finset.range (Da + 1), ∑ t ∈ Finset.range (Da + 1 - c),
          (homGet (levels.getD d []) c t).toReal * p0 ^ (Da - c - t) * p1 ^ t * p2 ^ c) *
          (3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d) =
        (∑ c ∈ Finset.range (Da + 1), ∑ t ∈ Finset.range (Da + 1 - c),
          (homGet (levels.getD d []) c t).toReal * p0 ^ (Da - c - t) * p1 ^ t * p2 ^ c) *
          ((3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d)) := by ring
    rw [hassoc, Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun c => ∑ t : Fin (Da - c + 1),
      (homGet (levels.getD d []) c t.val).toReal * p0 ^ (Da - c - t.val) * p1 ^ t.val * p2 ^ c *
        ((3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d)))]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      (homGet (levels.getD d []) c t).toReal * p0 ^ (Da - c - t) * p1 ^ t * p2 ^ c *
        ((3000 * u + 961 * v) ^ d * (100 : ℝ) ^ (15 - d)))]
    have hsub : Da - c + 1 = Da + 1 - c := by have := Finset.mem_range.mp hc; omega
    rw [hsub]
  rw [hLHS]
  unfold evalB21
  refine Finset.sum_le_sum fun c _ => ?_
  have hcc : 0 ≤ ((Nat.choose Da c.val : Nat) : ℝ) * p2 ^ c.val := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hcc
  refine Finset.sum_le_sum fun t _ => ?_
  have hct : 0 ≤ ((Nat.choose (Da - c.val) t.val : Nat) : ℝ) * p0 ^ (Da - c.val - t.val) * p1 ^ t.val := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hct
  unfold evalB1R
  refine Finset.sum_le_sum fun j _ => ?_
  have hcj : 0 ≤ ((Nat.choose 15 j.val : Nat) : ℝ) * u ^ j.val * v ^ (15 - j.val) := by positivity
  have hle := checkEntryUpperOct_sound Da bias Snum Sden c.val t.val j.val hDa30
    (Nat.lt_succ_iff.mp c.isLt) (Nat.lt_succ_iff.mp t.isLt) (Nat.lt_succ_iff.mp j.isLt)
    hSden levels hlen grid (hall c t j)
  rw [unbiasRow_getD bias ((grid.getD c.val []).getD t.val []) j.val (by rw [(hwf.2 c).2 t]; exact j.isLt)]
  nlinarith


/-- General radial-weight variant of `sum_buildChartLevel_eq`. -/
theorem sum_buildChartLevel_gen (D r : Nat) (hD : r * 15 ≤ D)
    (L1 L2 L3 : Nat × Nat × Nat) (wt : Nat → Nat) (g : Nat → ℝ)
    {p0 p1 p2 : ℝ} (hp : p0 + p1 + p2 = 1) :
    (∑ deg ∈ Finset.range 16,
      evalHom2D D (buildChartLevel D r L1 L2 L3 flatMonoms deg (wt deg)) p0 p1 p2 * g deg) =
    (flatMonoms.map fun (c, a, b, k) =>
      c.toReal * ((wt (a + b + k) : ℝ) * g (a + b + k) *
        ((L1.1 : ℝ) * p0 + (L1.2.1 : ℝ) * p1 + (L1.2.2 : ℝ) * p2) ^ (r * a) *
        ((L2.1 : ℝ) * p0 + (L2.2.1 : ℝ) * p1 + (L2.2.2 : ℝ) * p2) ^ (r * b) *
        ((L3.1 : ℝ) * p0 + (L3.2.1 : ℝ) * p1 + (L3.2.2 : ℝ) * p2) ^ (r * k))).sum := by
  rw [← sum_coeffAtTriple_eq (fun a b k =>
      (wt (a + b + k) : ℝ) * g (a + b + k) *
        ((L1.1 : ℝ) * p0 + (L1.2.1 : ℝ) * p1 + (L1.2.2 : ℝ) * p2) ^ (r * a) *
        ((L2.1 : ℝ) * p0 + (L2.2.1 : ℝ) * p1 + (L2.2.2 : ℝ) * p2) ^ (r * b) *
        ((L3.1 : ℝ) * p0 + (L3.2.1 : ℝ) * p1 + (L3.2.2 : ℝ) * p2) ^ (r * k)) flatMonoms flatMonoms_deg15]
  refine Finset.sum_congr rfl fun deg hdeg => ?_
  have hd15 : deg ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdeg)
  have hrd : r * deg ≤ D := le_trans (Nat.mul_le_mul_left r hd15) hD
  unfold buildChartLevel
  have hDeq : r * deg + (D - r * deg) = D := Nat.add_sub_of_le hrd
  conv_lhs => arg 1; rw [← hDeq]
  simp only [Nat.sub_eq, Nat.mul_eq]
  rw [Nat.add_sub_cancel_left, evalHom2D_mulHomLinIter, evalHom2D_scale, evalHom2D_buildHornerA]
  have hp1 : ((1 : Nat) : ℝ) * p0 + ((1 : Nat) : ℝ) * p1 + ((1 : Nat) : ℝ) * p2 = 1 := by
    simp only [Nat.cast_one, one_mul]; exact hp
  rw [hp1, one_pow, one_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb_le : b ≤ deg - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have habk : a + b + (deg - a - b) = deg := by omega
  rw [Nat.zero_add, coeffAtTriple_filter deg a b (deg - a - b) habk flatMonoms, habk]
  simp only [SNat.toReal]; ring

end Octahedron
