-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningTaylor
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF

/-! # Selected BBF channels of the signed running vacuum series -/

public section

namespace TiltedIsing.Impl.RG

/-- Before any internal summation, each row of the actual running
scalar splits into the signed BBF channels on its existing labelled
slots. The complete product of sourced and source-free children stays
in front of every channel. The channel has the selected covariance
product of the pinned-row estimate and the residual determinant of
the same history (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGRunningVacuumTerm_eq_bbfChannels
    (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel) (j : ℕ)
    (A : CoefficientRgFiniteSource F) (u : SourceRGRunningVacuumIndex) :
    let ⟨r, d, M, z⟩ := u
    let K (i : Fin (r + 1)) :=
      if i ∈ M.val then sourceRGSourceFieldDifference D shells H V₀ δ₀ j A
      else (sourceRGSourceFreeInput D shells H V₀ j).value
    let C := jetKernelOneStepCovariance (sourceRGPairing D shells j).value z
    sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A u =
      ((r + 1).factorial : ℂ)⁻¹ * (jetKernelOneStepDatumNormalization d.family *
        (jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask K)
            (jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
              (fun i => (Fin.cast d.vacuum i).elim0)) *
          ∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
            ∑ c ∈ compatibleContractionHistories S.toList d.family.blackVertex d.family.whiteVertex,
              renormalizedVertexBBFChannel d.family C S c)) := by
  classical
  rcases u with ⟨r, d, M, z⟩
  dsimp only [sourceRGRunningVacuumTerm, sourceRGVacuumForestRow]
  have heven (i : Fin (r + 1)) : Even (d.family.words i).length := d.length i ▸ d.even i
  rw [← renormalizedVertexCumulant_eq_forest _ heven, renormalizedVertexCumulant_eq_bbf _ heven]

end TiltedIsing.Impl.RG

end
