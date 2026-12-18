module

public import Mathlib

@[expose] public section

/-!
# Sharp symmetric logarithmic Sobolev limit for mean-field Gibbs measures on the torus

This is the statement surface of Theorem 1.1 of

  M. G. Delgadino, R. Gvalani, M. Rosenzweig, working manuscript on sharp mean-field
  logarithmic Sobolev rates (in revision; equation numbers refer to that manuscript).

Setting. `𝕋^d = ℝ^d/ℤ^d` with normalized Haar measure `m`; a confining potential
`V : 𝕋^d → ℝ` and a symmetric interaction `W : 𝕋^d × 𝕋^d → ℝ`, both continuous and semiconvex
in the distributional sense (`Hyp`, manuscript (1.2)). The `N`-particle Gibbs measure is
`dP_N = Z_N⁻¹ exp(-H_N) dm^{⊗N}`, `H_N(X) = ∑ᵢ V(xᵢ) + (1/(2N)) ∑ᵢⱼ W(xᵢ,xⱼ)`.

* `rSym V W N` is the optimal logarithmic Sobolev constant of `P_N` over symmetric functions:
  the infimum of `2 ℰ_N(f) / Ent_{P_N}(f²)` over symmetric `f ∈ H¹(P_N)` with positive entropy.
* `rStar V W` is the mean-field Polyak–Łojasiewicz constant
  `inf { D(ρ) / (2 G(ρ)) }` over probability densities `ρ` with `√ρ ∈ H¹(m)` and `G(ρ) > 0`,
  where `G` is the free-energy gap and `D` the free-energy dissipation.

The three compared theorems are:

* `SharpLSI.sharp_symmetric_lsi_limit`: `r_N^sym → r_*` in `ℝ≥0∞` as `N → ∞`.
* `SharpLSI.equilibrium_of_rStar_pos`: if `r_* > 0`, the free energy has a unique minimizer,
  with strictly positive Lipschitz density and strictly positive second variation on `L²₀(μ)`.
* `SharpLSI.sharp_symmetric_lsi_finiteN`: for every `0 < r < r_*`, eventually in `N`,
  `Ent_{P_N}(f²) ≤ (2/r) ℰ_N(f)` for all symmetric `f ∈ H¹(P_N)`.

Conventions a reader should check.

* Weak gradients on the torus are defined by integration by parts on the periodic lift
  (`IsWeakGrad`); `weakGrad f` is a chosen weak gradient and is `0` if none exists.
* `ent` is `ℝ≥0∞`-valued and equals `⊤` when `u` is not integrable.
* `dissipation` is `⊤` unless `√ρ ∈ H¹(m)` and `V + W*ρ` has a weak gradient.
* Infima over empty sets are `⊤` (`ℝ≥0∞` convention); the hypothesis `1 ≤ d` excludes the
  degenerate zero-dimensional torus.
* Symmetry of `f` is pointwise invariance under permutations of the particles.
* `ℰ_N` uses the full product gradient with no factor `1/N`.

Every definition below is copied verbatim from the proof development, where it lives under
`SharpSymmetricLSI/Infra`, `SharpSymmetricLSI/Defs` and `SharpSymmetricLSI/Statements`.
-/

set_option autoImplicit false

/-! ### Tori, configurations, periodic lift -/

section Torus

open MeasureTheory
open scoped ContDiff

namespace SharpLSI

/-- The unit flat torus `𝕋^d = ℝ^d/ℤ^d`. -/
abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

/-- Particle configurations `X_N = (x_1, …, x_N) ∈ (𝕋^d)^N`. -/
abbrev Config (N d : ℕ) := Fin N → Torus d

/-- The normalized Haar measure `m` on `𝕋^d`. -/
noncomputable abbrev haar (d : ℕ) : Measure (Torus d) := volume

/-- The periodic lift (covering map) `ℝ^ι → 𝕋^ι`. -/
def liftT {ι : Type*} (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

/-- A configuration as a point of the single torus `𝕋^{N × d}`. -/
def flat {N d : ℕ} (X : Config N d) : UnitAddTorus (Fin N × Fin d) := fun p => X p.1 p.2

/-- Inverse of `flat`. -/
def unflat {N d : ℕ} (Y : UnitAddTorus (Fin N × Fin d)) : Config N d := fun i k => Y (i, k)

/-- Permutation invariance `f ∘ σ = f` for all `σ ∈ S_N`. -/
def IsSymmetric {N d : ℕ} (f : Config N d → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (X : Config N d), f (X ∘ σ) = f X

end SharpLSI

end Torus

/-! ### Weak gradients and `H¹` -/

section WeakGrad

open MeasureTheory
open scoped ContDiff ENNReal

namespace SharpLSI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `g` is a weak gradient of `f` on the torus `𝕋^ι` (tested on the periodic lift). -/
structure IsWeakGrad (f : UnitAddTorus ι → ℝ) (g : UnitAddTorus ι → ι → ℝ) : Prop where
  locInt : LocallyIntegrable (f ∘ liftT)
  locInt_grad : ∀ k, LocallyIntegrable (fun x => g (liftT x) k)
  ibp : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ k : ι,
    ∫ x, f (liftT x) * fderiv ℝ φ x (Pi.single k 1) = -∫ x, g (liftT x) k * φ x

/-- `f` has a weak gradient. -/
def HasWeakGrad (f : UnitAddTorus ι → ℝ) : Prop := ∃ g, IsWeakGrad f g

open Classical in
/-- A chosen weak gradient (`0` if none exists). -/
noncomputable def weakGrad (f : UnitAddTorus ι → ℝ) : UnitAddTorus ι → ι → ℝ :=
  if h : HasWeakGrad f then h.choose else 0

/-- Squared Euclidean norm `|v|² = ∑ₖ vₖ²`. -/
def sqNorm (v : ι → ℝ) : ℝ := ∑ k, v k ^ 2

/-- The weighted Sobolev space `H^1(P)` on the torus `𝕋^ι`. -/
def MemH1 (P : Measure (UnitAddTorus ι)) (f : UnitAddTorus ι → ℝ) : Prop :=
  HasWeakGrad f ∧ MemLp f 2 P ∧ MemLp (fun x => Real.sqrt (sqNorm (weakGrad f x))) 2 P

variable {N d : ℕ}

/-- `H^1(P)` on `(𝕋^d)^N`, through the identification with `𝕋^{N × d}`. -/
def MemH1C (P : Measure (Config N d)) (f : Config N d → ℝ) : Prop :=
  MemH1 (P.map flat) (f ∘ unflat)

/-- The weak partial gradient `∇_i f (X) ∈ ℝ^d` on `(𝕋^d)^N`: component `k` of `∇_i f`. -/
noncomputable def weakGradC (f : Config N d → ℝ) (X : Config N d) (i : Fin N) (k : Fin d) : ℝ :=
  weakGrad (f ∘ unflat) (flat X) (i, k)

/-- `∑ᵢ |∇ᵢ f (X)|²`, the squared full product gradient. -/
noncomputable def gradSqC (f : Config N d → ℝ) (X : Config N d) : ℝ :=
  ∑ i, ∑ k, weakGradC f X i k ^ 2

end SharpLSI

end WeakGrad

/-! ### Entropy -/

section Entropy

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SharpLSI

section Ent

variable {α : Type*} [MeasurableSpace α]

open Classical in
/-- `Ent_P(u)`, in `ℝ≥0∞`: `∫ ū · klFun(u/ū) dP` with `ū = ∫ u dP` and
`klFun x = x log x + 1 - x`; `⊤` if `u` is not integrable. -/
noncomputable def ent (P : Measure α) (u : α → ℝ) : ℝ≥0∞ :=
  if Integrable u P then
    ∫⁻ x, ENNReal.ofReal ((∫ y, u y ∂P) * klFun (u x / ∫ y, u y ∂P)) ∂P
  else ⊤

end Ent

end SharpLSI

end Entropy

/-! ### The standing hypotheses (1.2) -/

section Hypotheses

open MeasureTheory
open scoped ContDiff

namespace SharpLSI

/-- The second directional derivative `∂_ξ ∂_ξ φ (x)`. -/
noncomputable def secondDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (ξ : E) (x : E) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ

/-- Hypotheses (1.2) with constants `K_V`, `K_W`. -/
structure Hyp {d : ℕ} (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (KV KW : ℝ) : Prop where
  KV_nonneg : 0 ≤ KV
  KW_nonneg : 0 ≤ KW
  continuous_V : Continuous V
  continuous_W : Continuous (Function.uncurry W)
  /-- `D²V ≥ -K_V I_d` in the sense of distributions on the whole torus. -/
  semiconvex_V : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ x, 0 ≤ φ x) → ∀ ξ : Fin d → ℝ,
      -KV * (∑ k, ξ k ^ 2) * ∫ x, φ x ≤ ∫ x, V (liftT x) * secondDirDeriv φ ξ x
  /-- `D²W ≥ -K_W I_{2d}` in the sense of distributions on the whole torus `𝕋^d × 𝕋^d`. -/
  semiconvex_W : ∀ φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ p, 0 ≤ φ p) → ∀ ξ : (Fin d → ℝ) × (Fin d → ℝ),
      -KW * (∑ k, ξ.1 k ^ 2 + ∑ k, ξ.2 k ^ 2) * ∫ p, φ p ≤
        ∫ p, W (liftT p.1) (liftT p.2) * secondDirDeriv φ ξ p
  symm : ∀ x y, W x y = W y x
  diag : ∀ x, W x x = 0

end SharpLSI

end Hypotheses

/-! ### Mean-field free energy (1.5) -/

section FreeEnergy

open MeasureTheory InformationTheory

namespace SharpLSI

variable {d : ℕ}

/-- `ρ(V) = ∫ V dρ`. -/
noncomputable def potE (V : Torus d → ℝ) (ρ : Measure (Torus d)) : ℝ := ∫ x, V x ∂ρ

/-- `W(ρ,η) = ∬ W(x,y) dρ(x) dη(y)`. -/
noncomputable def interE (W : Torus d → Torus d → ℝ) (ρ η : Measure (Torus d)) : ℝ :=
  ∫ y, ∫ x, W x y ∂ρ ∂η

/-- The mean-field free energy `F(ρ) = H(ρ|m) + ρ(V) + ½ W(ρ,ρ)` (manuscript (1.5)). -/
noncomputable def freeEnergy (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Measure (Torus d)) : EReal :=
  ((klDiv ρ (haar d) : ENNReal) : EReal) + ((potE V ρ + interE W ρ ρ / 2 : ℝ) : EReal)

/-- `F_* = inf_{𝒫(𝕋^d)} F`. -/
noncomputable def Fstar (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : EReal :=
  ⨅ ρ : ProbabilityMeasure (Torus d), freeEnergy V W ρ

/-- The free-energy gap `G(ρ) = F(ρ) - F_*` (manuscript (1.5)). -/
noncomputable def gap (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Measure (Torus d)) : EReal :=
  freeEnergy V W ρ - Fstar V W

/-- `μ` minimizes `F` over `𝒫(𝕋^d)`. -/
def IsMinimizer (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (μ : ProbabilityMeasure (Torus d)) : Prop :=
  freeEnergy V W μ = Fstar V W

end SharpLSI

end FreeEnergy

/-! ### Dissipation (1.6) and the mean-field constant `r_*` (1.7) -/

section Dissipation

open MeasureTheory
open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- The measure `ρ m` with density `ρ` w.r.t. Haar measure. -/
noncomputable def densMeasure (ρ : Torus d → ℝ) : Measure (Torus d) :=
  (haar d).withDensity (fun x => ENNReal.ofReal (ρ x))

/-- `(W*ρ)(x) = ∫ W(x,y) dρ(y)` for a density `ρ` (manuscript (1.6)). -/
noncomputable def convDens (W : Torus d → Torus d → ℝ) (ρ : Torus d → ℝ) (x : Torus d) : ℝ :=
  ∫ y, W x y * ρ y ∂haar d

open Classical in
/-- The dissipation `D(ρ)` (manuscript (1.6)), `⊤` unless `√ρ ∈ H^1(m)`. -/
noncomputable def dissipation (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Torus d → ℝ) : ℝ≥0∞ :=
  if MemH1 (haar d) (fun x => Real.sqrt (ρ x)) ∧
      HasWeakGrad (fun x => V x + convDens W ρ x) then
    ∫⁻ x, ENNReal.ofReal (∑ k, (2 * weakGrad (fun y => Real.sqrt (ρ y)) x k +
      Real.sqrt (ρ x) * weakGrad (fun y => V y + convDens W ρ y) x k) ^ 2) ∂haar d
  else ⊤

/-- The admissible densities of (1.7). -/
def Admissible (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (ρ : Torus d → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x ∂haar d = 1 ∧ MemH1 (haar d) (fun x => Real.sqrt (ρ x)) ∧
    0 < gap V W (densMeasure ρ)

/-- `r_*` (manuscript (1.7)). -/
noncomputable def rStar (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : ℝ≥0∞ :=
  ⨅ ρ ∈ {ρ | Admissible V W ρ}, dissipation V W ρ / (2 * (gap V W (densMeasure ρ)).toENNReal)

end SharpLSI

end Dissipation

/-! ### Gibbs measure (1.1) and the particle constant `r_N^sym` (1.8) -/

section Gibbs

open MeasureTheory
open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- The Hamiltonian `H_N` (manuscript (1.1)). -/
noncomputable def hamiltonian (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ)
    (X : Config N d) : ℝ :=
  ∑ i, V (X i) + 1 / (2 * (N : ℝ)) * ∑ i, ∑ j, W (X i) (X j)

/-- The partition function `Z_N = ∫ e^{-H_N} dm^{⊗N}`. -/
noncomputable def partitionFn (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ :=
  ∫ X : Config N d, Real.exp (-hamiltonian V W N X)

/-- The canonical Gibbs measure `P_N` (manuscript (1.1)). -/
noncomputable def gibbs (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) :
    Measure (Config N d) :=
  (volume : Measure (Config N d)).withDensity
    (fun X => ENNReal.ofReal (Real.exp (-hamiltonian V W N X) / partitionFn V W N))

/-- `ℰ_N(f) = ∫ ∑ᵢ |∇ᵢ f|² dP_N` (manuscript (1.8)). -/
noncomputable def energy (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ)
    (f : Config N d → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (gradSqC f X) ∂gibbs V W N

/-- `r_N^sym` (manuscript (1.8)). -/
noncomputable def rSym (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Config N d → ℝ | MemH1C (gibbs V W N) f ∧ IsSymmetric f ∧
      0 < ent (gibbs V W N) (fun X => f X ^ 2)},
    2 * energy V W N f / ent (gibbs V W N) (fun X => f X ^ 2)

end SharpLSI

end Gibbs

/-! ### Equilibrium objects (2.1) -/

section Equilibrium

open MeasureTheory

namespace SharpLSI

variable {d : ℕ}

/-- `h ∈ L²_0(μ)`. -/
def MemL20 (μ : Measure (Torus d)) (h : Torus d → ℝ) : Prop :=
  MemLp h 2 μ ∧ ∫ x, h x ∂μ = 0

/-- `T h = P_{μ,0}[W*(μh)]` (manuscript (2.1)). -/
noncomputable def Top (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d)) (h : Torus d → ℝ)
    (x : Torus d) : ℝ :=
  (∫ y, W x y * h y ∂μ) - ∫ x', (∫ y, W x' y * h y ∂μ) ∂μ

/-- The quadratic form `⟨h, (I+T)h⟩_{L²(μ)}` of the second variation (manuscript (2.1)). -/
noncomputable def secondVar (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (h : Torus d → ℝ) : ℝ :=
  ∫ x, h x * (h x + Top W μ h x) ∂μ

end SharpLSI

end Equilibrium

/-! ### Theorem 1.1 -/

section Theorem

open MeasureTheory Filter Topology InformationTheory
open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- `μ` has a strictly positive Lipschitz density `p` w.r.t. Haar measure. -/
def HasPosLipDensity (μ : ProbabilityMeasure (Torus d)) (p : Torus d → ℝ) : Prop :=
  (∀ x, 0 < p x) ∧ (∃ L, LipschitzWith L p) ∧ (μ : Measure (Torus d)) = densMeasure p

/-- The finite-`N` conclusion (1.10) of Theorem 1.1. -/
def FiniteNConclusion (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rStar V W →
    ∃ Nr : ℕ, ∀ N : ℕ, Nr ≤ N → ∀ f : Config N d → ℝ,
      MemH1C (gibbs V W N) f → IsSymmetric f →
        ent (gibbs V W N) (fun X => f X ^ 2) ≤ ENNReal.ofReal (2 / r) * energy V W N f

/-- Theorem 1.1, (1.9): `lim_{N→∞} r_N^sym = r_*` in `ℝ≥0∞`. -/
theorem sharp_symmetric_lsi_limit {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) :
    Tendsto (fun N => rSym V W N) atTop (𝓝 (rStar V W)) := by
  sorry

/-- Theorem 1.1, the equilibrium assertions when `r_* > 0`: the minimizer of the free energy
is unique, has a strictly positive Lipschitz density, and its second variation is strictly
positive on `L²_0(μ)`. -/
theorem equilibrium_of_rStar_pos {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W) :
    (∃! μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ) ∧
    ∀ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ →
      (∃ p, HasPosLipDensity μ p) ∧
      ∀ h : Torus d → ℝ, MemL20 μ h → ¬ (h =ᵐ[(μ : Measure (Torus d))] 0) →
        0 < secondVar W μ h := by
  sorry

/-- Theorem 1.1, (1.10): for every `0 < r < r_*`, eventually in `N`, the symmetric logarithmic
Sobolev inequality `Ent_{P_N}(f²) ≤ (2/r) ℰ_N(f)` holds. -/
theorem sharp_symmetric_lsi_finiteN {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) : FiniteNConclusion V W := by
  sorry

end SharpLSI

end Theorem
