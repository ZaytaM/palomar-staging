module

public import SharpSymmetricLSI.StatementDefs
public import SharpSymmetricLSI.Defs.D05_FreeEnergy

@[expose] public section

/-!
# D6: free-energy dissipation (1.6)

For a density `ρ` with `√ρ ∈ H^1(m)`:
`D(ρ) = ∫ |2∇√ρ + √ρ ∇(V + W*ρ)|² dm`, `(W*ρ)(x) = ∫ W(x,y) dρ(y)`.
`D(ρ) = ⊤` off this set. `∇(V + W*ρ)` is the weak gradient of the (Lipschitz, under (1.2))
function `V + W*ρ`; its existence is required in the definition (it holds under (1.2)).
-/

open MeasureTheory
open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- `(W*ρ)(x) = ∫ W(x,y) dρ(y)` for a measure `ρ`. -/
noncomputable def convMeas (W : Torus d → Torus d → ℝ) (ρ : Measure (Torus d)) (x : Torus d) :
    ℝ :=
  ∫ y, W x y ∂ρ

end SharpLSI
