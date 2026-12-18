module

public import SharpSymmetricLSI.StatementDefs
public import SharpSymmetricLSI.Infra.Torus
public import SharpSymmetricLSI.Infra.TorusLift

@[expose] public section

/-!
# Weak gradients and `H^1` on tori

Weak gradients on a torus are defined through the periodic lift: `g` is a weak gradient of `f`
if `f ∘ liftT` and `g_k ∘ liftT` are locally integrable on `ℝ^ι` and, for every smooth compactly
supported `φ` on `ℝ^ι` and every coordinate `k`,
`∫ f(πx) ∂_k φ(x) dx = -∫ g_k(πx) φ(x) dx`.

`MemH1 P f`: `f` has a weak gradient, `f ∈ L²(P)` and `|∇f| ∈ L²(P)` (Euclidean norm). For the
measures in the manuscript (densities bounded above and below w.r.t. Haar measure) this is the
weighted Sobolev space `H^1(P)`.

`weakGrad f` is a chosen weak gradient (junk `0` if none exists); weak gradients are unique
almost everywhere (`weakGrad_ae_unique`), so all integrals against measures absolutely
continuous w.r.t. Haar measure are independent of the choice.
-/

open MeasureTheory
open scoped ContDiff ENNReal

namespace SharpLSI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weak gradients are unique almost everywhere (w.r.t. Haar measure). -/
theorem weakGrad_ae_unique {f : UnitAddTorus ι → ℝ} {g g' : UnitAddTorus ι → ι → ℝ}
    (hg : IsWeakGrad f g) (hg' : IsWeakGrad f g') : g =ᵐ[volume] g' := by
  have hk : ∀ k, (fun x => g (liftT x) k) =ᵐ[(volume : Measure (ι → ℝ))]
      fun x => g' (liftT x) k := by
    intro k
    apply ae_eq_of_integral_contDiff_smul_eq (hg.locInt_grad k) (hg'.locInt_grad k)
    intro φ hφ hφc
    have h1 := hg.ibp φ hφ hφc k
    have h2 := hg'.ibp φ hφ hφc k
    simp only [smul_eq_mul]
    have e1 : ∫ x, φ x * g (liftT x) k = ∫ x, g (liftT x) k * φ x := by simp_rw [mul_comm]
    have e2 : ∫ x, φ x * g' (liftT x) k = ∫ x, g' (liftT x) k * φ x := by simp_rw [mul_comm]
    rw [e1, e2]
    linarith
  have hall : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), ∀ k, g (liftT x) k = g' (liftT x) k :=
    ae_all_iff.mpr hk
  filter_upwards [ae_of_ae_liftT (p := fun y => ∀ k, g y k = g' y k) hall] with y hy
  funext k
  exact hy k

/-- The Dirichlet integral `∫ |∇f|² dP`, in `ℝ≥0∞`. -/
noncomputable def dirichlet (P : Measure (UnitAddTorus ι)) (f : UnitAddTorus ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (sqNorm (weakGrad f x)) ∂P

/-! ### Configuration spaces -/

variable {N d : ℕ}

end SharpLSI
