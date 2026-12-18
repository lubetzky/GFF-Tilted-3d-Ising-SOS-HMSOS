-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainCanonical
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSelfSupport

/-! # Complete-label pre-trim estimate for a marked unary contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The sum over compatible histories, complete labels and marked entries
of one canonical unary datum, with its original factorials. -/
theorem wickMarkedSelf_pretrim_le_of_shell [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ R η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) (η * c₁) (η * cΓ))
    (hS : S.HasDisplacementBound R) (hT : T.HasDisplacementBound R) (hR : 0 < R) (hη : 0 < η)
    (z : JetKernelOneStepCanonicalSelfIndex) (K : JetKernel p) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hK : wickJoinedNormAt K κ b (infraredScale D k) < ⊤) :
    let s := infraredScale D k
    let d := z.datum
    let A := sineBranchDegreeWeight b s (d.degree 0 + 2) *
      ∑ l, if jetKernelOneStepWordColorMask (d.color 0) l then wickChildLabelBudget K κ s l else 0
    (∑ i : WickMarkedRootIndex d.family,
      (wickJoinedReweight (wickMarkedRoot g dg s ζ d.family d.mask (fun _ => K) i)
        κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal
      (250 * η * (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖))
        (Real.sqrt ((5 / 4) * cΓ) / b) (2 * (c₁ / cΓ)) * A)) := by
  intro s d A
  have hh := wickMarkedPlain_canonicalPretrim_le_of_shell D k hκ hb S T hS hT hR hη
    (r := 0) d (fun _ => K) ζ hζ (fun _ => hK)
  have he :
      (∑ l : Fin (d.degree 0 + 2) → JetLeg,
        if jetKernelOneStepWordColorMask (d.color 0) l then
          sineBranchDegreeWeight b s (d.degree 0 + 2) * wickChildLabelBudget K κ s l else 0) = A := by
    unfold A
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    split_ifs <;> simp
  dsimp only at hh
  rw [Fin.prod_univ_one] at hh
  refine hh.trans_eq ?_
  exact congrArg (fun u => ENNReal.ofReal (250 * η * (sineBranchWeight d
    (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt ((5 / 4) * cΓ) / b) (2 * (c₁ / cΓ)) * u))) he

end TiltedIsing.Impl.RG.Packet3
