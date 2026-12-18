module

public import SharpSymmetricLSI.StatementDefs
public import SharpSymmetricLSI.Infra.Torus

@[expose] public section

/-!
# D2: the standing hypotheses (1.2)

Manuscript (1.2): `V : 𝕋^d → ℝ`, `W : 𝕋^d × 𝕋^d → ℝ` finite-valued, there exist `K_V, K_W ≥ 0`
with `D²V ≥ -K_V I_d`, `D²W ≥ -K_W I_{2d}` as distributional inequalities on the whole torus,
`W(x,y) = W(y,x)`, `W(x,x) = 0`, the last two for the (bounded) Lipschitz representatives.

Encoding (owner decision 2026-10-03): the distributional Hessian bounds are tested on the
periodic lift against smooth, compactly supported, nonnegative `φ` and every direction `ξ`
(Euclidean norm). `V`, `W` are taken continuous: the symmetry/diagonal conditions concern the
Lipschitz representatives, which are the unique continuous ones; the existence of that
representative from the a.e. hypothesis is Appendix A.1 (R35). REVIEW.
-/

open MeasureTheory
open scoped ContDiff

namespace SharpLSI

end SharpLSI
