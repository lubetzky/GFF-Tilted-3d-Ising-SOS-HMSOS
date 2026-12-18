-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticSeries
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput

/-! # Auxiliary scalar logarithm from the signed word orders -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped ENNReal

/-- At the prescribed ratio a summable envelope of the absolute vacuum
word orders gives scalar log summability for the same masked input on
the torus. -/
theorem finiteWindowVacuumLog_summable_of_maskedRows_and_orderEnvelope_atRatio
    {I : Type} (D : AdaptedInfraredCutoffData) (B : ℝ) (j : ℕ) (z : ℂ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let Q := nativeReceivingLowModeProjection c B j
    let b := basis (irDim c B)
    let C := P.shellCovariance c B j z
    ∀ (A : Alg (irDim c B)) (Y : I → Alg (irDim c B)),
      (∀ u, Summable (fun i => ‖b.coord u (Q (Y i))‖)) →
      (∀ u, HasSum (fun i => b.coord u (Q (Y i))) (b.coord u (Q A))) →
      ∀ E : ℕ → ℝ≥0∞, (∑' r, E r) < ⊤ →
        (∀ r : ℕ, (∑' p : Fin (r+1) → I, ‖((r+1).factorial : ℂ)⁻¹ *
          scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
            (fun i => splitAlg (substitute (Y (p i))))))‖ₑ) ≤ E r) →
        Summable (fun r => ‖scalarPart (stepLogCoefficient C (substitute A) r)‖) := by
  intro c P Q b C A Y hY hRead E hE hPrice
  have hScalar (X : Alg (irDim c B)) : scalarPart (Q X) = scalarPart X := by
    simp only [Q, nativeReceivingLowModeProjection_eq, scalarPart, Module.Basis.coord_apply,
      repr_torus, Finset.prod_empty, one_mul]
  have hMajorant (r : ℕ) :
      ‖scalarPart (stepLogCoefficient C (substitute A) (r+1))‖ₑ ≤ E r := by
    have hSum := (auxiliaryCumulant_hasSum_of_maskedRows (k := r+1) (I := fun _ => I)
      D B j z (fun _ => Y) (fun _ => A) (fun _ => hY) (fun _ => hRead)
      scalarPart hScalar).mul_left (((r+1).factorial : ℂ)⁻¹)
    rw [stepLogCoefficient_eq_cumulant, map_smul, map_smul, smul_eq_mul]
    exact (hSum.enorm_le_of_bounded ENNReal.summable.hasSum (fun _ => le_rfl)).trans (hPrice r)
  apply (summable_nat_add_iff 1).mp
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  exact ((ENNReal.tsum_le_tsum hMajorant).trans_lt hE).ne

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
