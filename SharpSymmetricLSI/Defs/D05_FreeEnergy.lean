module

public import SharpSymmetricLSI.StatementDefs
public import SharpSymmetricLSI.Infra.Entropy
public import SharpSymmetricLSI.Defs.D02_Hypotheses
public import SharpSymmetricLSI.Paper.FreeEnergyMin

@[expose] public section

/-!
# D5: mean-field free energy (1.5)

`F(ρ) = H(ρ|m) + ρ(V) + ½ W(ρ,ρ)`, `F_* = min F`, `G(ρ) = F(ρ) - F_*`, with
`ρ(V) = ∫ V dρ` and `W(ρ,η) = ∬ W(x,y) dρ(x) dη(y)`.

`F` is `EReal`-valued (`⊤` off finite entropy). `F_*` is defined as the infimum over
probability measures; that it is attained (manuscript: compactness and lower semicontinuity)
is the lemma `exists_minimizer`.
-/

open MeasureTheory InformationTheory

namespace SharpLSI

variable {d : ℕ}

/-- Sanity lemma for D5: under (1.2), `F` attains its infimum (manuscript, after (1.5):
compactness of `𝒫(𝕋^d)` and lower semicontinuity), and `F_*` is finite. -/
theorem exists_minimizer {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hyp : Hyp V W KV KW) :
    (∃ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ) ∧ Fstar V W ≠ ⊤ ∧
      Fstar V W ≠ ⊥ :=
  exists_minimizer_aux hyp

end SharpLSI
