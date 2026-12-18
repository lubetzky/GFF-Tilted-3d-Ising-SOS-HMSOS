-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalFrame
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinear
import Mathlib.Tactic

/-! # The measured shell and field factors at the matched member -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- At any causal matched member, the numbered-grid eigenvalue is the
actual planar recursion multiplier at the same shifted momentum. Its
complete outgoing field factor is the planar prescribed normalization
at half the even exterior degree. These two ties include the bare
annulus (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledShell_physicalGrid_matches_planarWick
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) :
    let G := hmsosSampledShell_physicalGrid D O.flow.history Γ θ grid
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    ∀ j,
      (∀ a, G.eigenvalue j a = O.normalizedShells j (grid a).1
        (finiteVolumeBBFGridMomentum Γ τ (grid a))) ∧
      (∀ k : ℕ, (G.fieldScale j) ^ (2 * k) = (O.prescribedHistory.normalization j)⁻¹ ^ k) := by
  intro G τ j
  have hZ : ∀ l, 0 <
      (criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)).Z l := by
    intro l
    obtain ⟨_, _, -, -, -, hH, -, hNorm, -, -, -⟩ := hO
    rw [hH, ← hNorm]
    exact O.referenceNormalization_pos l
  have hsq := hmsosSampledShell_physicalGrid_fieldScale_sq D O.flow.history Γ θ grid hZ j
  have hnorm := O.prescribedNormalization_eq_of_flowIsCausal hO j
  refine ⟨?_, fun k => ?_⟩
  · intro a
    obtain ⟨_, _, -, -, -, hH, -, -, hShell, -, -⟩ := hO
    dsimp only [G, hmsosSampledShell_physicalGrid]
    rw [hH, hShell]
  · rw [pow_mul]
    change ((hmsosSampledShell_physicalGrid D O.flow.history Γ θ grid).fieldScale j ^ 2) ^ k = _
    rw [hsq, hnorm]

end TiltedIsing.Impl.Transfer

end
