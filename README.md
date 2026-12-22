# Regular Octahedron Translative Packing Upper Bound (`δ_T(Oct) ≤ 0.950481232`)

Self-contained Lean `v4.36.0` / Mathlib `v4.36.0` formalization proving that the 3D translative packing density of the regular octahedron satisfies

$$\delta_T(\mathrm{Oct}) \le \frac{950\,481\,232}{1\,000\,000\,000} = 0.950481232,$$

strictly improving Dostert, Guzmán, de Oliveira Filho, and Vallentin (*Discrete Comput. Geom.* 58, 2017, `0.972912750`; unchanged in Dostert's 2017 doctoral dissertation Table 3.3; also strictly improving Anders Houlberg's own congruent-packing preprint bound `0.972854901` (`DOI: 10.5281/zenodo.25448100`)), and closing **`87.81%`** of Dostert et al.'s gap to Minkowski's optimal lattice packing density `18/19 ≈ 0.947368421` (Minkowski 1904).

This formalization verifies inside Lean `v4.36.0` the regular-octahedron theorem from Anders Houlberg, *"Computer-Assisted Upper Bounds for Translative Packings of Three-Dimensional Platonic and Archimedean Polytopes"* (`DOI: 10.5281/zenodo.25494357`), eliminating all floating-point arithmetic and C++ interval arithmetic.

## Headline Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

| Theorem | Statement | Axioms |
|---|---|---|
| `Octahedron.upper_bound` | `deltaT ≤ (950481232 : ℝ≥0∞) / 1000000000` | `propext`, `Classical.choice`, `Quot.sound` |
| `Octahedron.oct_beats_prior_record` | `deltaT ≤ 950481232 / 1000000000 ∧ deltaT < 972912750 / 1000000000` | `propext`, `Classical.choice`, `Quot.sound` |

- **Zero `sorry`** in `Solution.lean` and all imported `Octahedron.*` modules (only the two intended stubs in `Challenge.lean`).
- **Zero `native_decide`**, zero `ofReduceBool`, zero floating-point arithmetic (`Float`), zero `unsafe`/`partial`/`extern`.
- **100% `module` headers** across all 41 `.lean` files (`Challenge.lean` imports only Mathlib; `Solution.lean` does not import `Challenge.lean`).
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`).
- **License:** `CC-BY-NC-SA-4.0` (see `LICENSE`).

## Proof Architecture
- `Challenge.lean` / `Octahedron/Defs.lean`: Textbook definitions of `Oct` (convex hull of the 6 vertices `(±1, 0, 0), (0, ±1, 0), (0, 0, ±1)`, all 12 edges of Euclidean length `√2`), `Packing X` (arbitrary translative packings permitting boundary contact, with no periodicity, countability, or measurability assumption on `X`), `upperDensity X`, and `deltaT`.
- `Octahedron/HermiteFourier.lean`, `Octahedron/CohnElkies.lean`, `Octahedron/Geometry.lean`, `Octahedron/PackingBound.lean`: 3D Gaussian–Hermite Fourier transform, 3D Poisson summation, 3D Cohn–Elkies linear programming bound for arbitrary packings, exact H-representation `Oct = {x | |x₀| + |x₁| + |x₂| ≤ 1}`, difference-body separation implication for disjoint open translates (`|d₀| + |d₁| + |d₂| ≥ 2`), and `volume Oct ≤ 4/3`.
- `Octahedron/CholeskyNat.lean`, `Octahedron/CertW1..3.lean`, `Octahedron/GramCore.lean`, `Octahedron/GramW.lean`, `Octahedron/Kronecker.lean`, `Octahedron/CheckGram1..3.lean`, `Octahedron/PolyIdentities.lean`: Pure GMP-`Nat` PSD verification of all 10 `W_int` irrep blocks (`S = 2^40`, 342 rows total) via a scaled Cholesky approximation with an exact integer diagonal-dominance check on the symmetric residual + 54 1D-Kronecker polynomial identities proving `f̂(u) ≥ 0` everywhere on `ℝ^3` and exact origin values `f(0), f̂(0)`.
- `Octahedron/CertS1A..B.lean`, `Octahedron/CertS2A..C.lean`, `Octahedron/GramTail.lean`, `Octahedron/CheckTail1..3.lean`, `Octahedron/TailSOS.lean`: Global Putinar Tail-SOS certificate proving `P(z) <= 0` for `|z|^2 >= 38825361/4000000` via 20 pure GMP-`Nat` PSD blocks (10 `S1` blocks, 287 rows + 10 projected `S2` blocks, 342 rows, projected onto the 174 orbit-coefficient equations) certified by a scaled Cholesky approximation with an exact integer diagonal-dominance check on the symmetric residual and 27 1D-Kronecker polynomial identities at `W = 2^136`.
- `Octahedron/BernsteinNat.lean`, `Octahedron/BernsteinTree.lean`, `Octahedron/BernBridge.lean`, `Octahedron/CertExt1*.lean`: Bounded sphere-pruned rectangular tensor-degree `(Da = 30, Dr = 15)` pure GMP-`Nat` Bernstein subdivision certificate (46 splits: 18 radial + 28 angular; 35 negative leaves + 12 supporting-hyperplane sphere-pruned leaves) proving strict negativity on the remaining compact exterior sliver `y_0 + y_1 + y_2 >= 31/10`, `|y|^2 < 38825361/4000000`.
- `Octahedron/Main.lean` / `Solution.lean`: Final assembly proving `Octahedron.upper_bound` and `Octahedron.oct_beats_prior_record`.

## Build and Verification Commands

```bash
# 1. Verify repository manifest
shasum -a 256 -c SHA256SUMS.txt

# 2. Strict zero-warning build of library and Solution (Challenge has 2 intended stubs)
lake --wfail build
lake build Challenge

# 3. Lean kernel fresh replay
lake env leanchecker --fresh -v Solution
```
