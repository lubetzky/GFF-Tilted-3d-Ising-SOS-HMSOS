-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.JetKernelSymbolJets

/-! # The diagonal contraction in the canonical plane Fourier dictionary -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A signed raw colour with jet-kernel inputs has the canonical contraction's
zero-momentum symbol after pinning the first outgoing field. The equality
also covers colours whose retained degree differs from two. -/
theorem routeB_pinnedRawColor_eq_canonicalSymbol_at_zero
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p) (α : Fin 2 → Fin 4) :
    (∑' u : ℤ × ℤ, sourceRGRawColorContraction g r d (fun i => (K i).value)
        2 (fun i => (α i, JetMultiIndex.zero)) ![0,u]) =
      (JetKernel.oneStepColorContraction g r d K).symbol 1 α 0 := by
  rw [JetKernel.symbol_at_zero]
  let E : RGAnchoredPositionTuple 1 ≃ ℤ × ℤ :=
    { toFun := fun x => x.val 1
      invFun := fun u => ⟨![0,u], rfl⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        fin_cases i
        · exact x.property.symm
        · rfl
      right_inv := fun _ => rfl }
  rw [← E.symm.tsum_eq (fun x : RGAnchoredPositionTuple 1 =>
    (JetKernel.oneStepColorContraction g r d K).value 2 (fun i => (α i, JetMultiIndex.zero)) x.val)]
  apply tsum_congr
  intro u
  have hVal (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      sourceRGRawColorContraction g r d (fun i => (K i).value) n a x =
        (JetKernel.oneStepColorContraction g r d K).value n a x := by
    unfold sourceRGRawColorContraction sourceRGRawSector JetKernel.oneStepColorContraction
      JetKernel.oneStepMaskedContraction JetKernel.oneStepSector
    rfl
  exact hVal 2 _ _

end TiltedIsing.Impl.RG.Packet3
