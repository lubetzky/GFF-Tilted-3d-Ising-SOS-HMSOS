-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellTransport
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import TiltedIsing.Impl.RG.DiracParityBerezinChange
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledGaussianStart
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellTransport
import Mathlib.Tactic

/-! # Terminal transport of the sourced sampled prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

/-- The two descriptions of the terminal Gaussian use the same covariance
when pulled back to the incoming fields. The first pair of colour maps is
the discarded part of the numbered frame. The second pair allows the
terminal covariance to be expressed in the rescaled discarded fields.
`t` is the selected-field scale and `k` is the diagonal kinetic symbol
before that scale (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure HmsosCanonicalSampledTerminalFrameInputs {d n : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix d n) (S : HmsosCanonicalSampledSplitGaussian n)
    (frame : GeneratorSpace d →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace 2)) : Prop where
  terminal :
    ∃ (B W B' W' : Fin d → Fin n → ℂ) (q : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2)
      (t : ℂ) (k : Fin 2 → ℂ),
      frame = (firstStepGaussianLinearGeneratorMap B W).prod q ∧
      G.integrated = firstStepGaussianLinearGeneratorMap B' W' ∧
      G.retained = t • q ∧
      (∀ i l, ∑ a, ∑ b, B i a * S.covariance G.J a b * W l b =
        ∑ a, ∑ b, B' i a * G.covariance a b * W' l b) ∧
      S.selectedReadout G.J = hmsosSampledSelectedMap t k ∧
      G.quadratic = bilinearForm 2 (Matrix.diagonal fun i => t ^ 2 * k i)

set_option backward.isDefEq.respectTransparency false in
/-- On the numbered frame the terminal Gaussian in the sampled prefix is
the discarded Gaussian followed by the selected kinetic and field map.
The assertion is at the polynomial level and applies at vanishing selected
symbols (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledTerminalTransport_of_frame {d n : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix d n) (S : HmsosCanonicalSampledSplitGaussian n)
    (frame : GeneratorSpace d →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace 2))
    (H : HmsosCanonicalSampledTerminalFrameInputs G S frame) (U : Algebra d) :
    S.selectedReadout G.J (externalCovarianceFunctional (S.covariance G.J)
      (ExteriorAlgebra.map frame U)) =
      finiteVolumeShellMoment G.covariance G.integrated G.retained U * NormedSpace.exp G.quadratic := by
  obtain ⟨B, W, B', W', q, t, k, rfl, hi, hr, hC, hRead, hQuad⟩ := H.terminal
  let s : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2 := t • LinearMap.id
  let C := S.covariance G.J
  let p := firstStepGaussianLinearGeneratorMap B W
  let p' := firstStepGaussianLinearGeneratorMap B' W'
  let X := ExteriorAlgebra.map (LinearMap.id.prod q) U
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i l => ∑ a, ∑ b, B i a * C a b * W l b
  have hD : D = (Matrix.of fun i l => ∑ a, ∑ b, B' i a * G.covariance a b * W' l b) := by
    ext i l
    exact hC i l
  have hFrame : (p.prod q) = (p.prodMap (LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] _)).comp
      (LinearMap.id.prod q) := by
    apply LinearMap.ext
    intro v
    rfl
  have hFinal : p'.prod (t • q) = (p'.prodMap s).comp (LinearMap.id.prod q) := by
    apply LinearMap.ext
    intro v
    rfl
  have hMoment : ExteriorAlgebra.map s (externalCovarianceFunctional C
      (ExteriorAlgebra.map (p.prod q) U)) =
      finiteVolumeShellMoment G.covariance G.integrated G.retained U := by
    rw [hFrame, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
      externalCovarianceFunctional_colourLinear_naturality, ExteriorAlgebra.map_id, AlgHom.id_apply]
    change ExteriorAlgebra.map s (externalCovarianceFunctional D X) = _
    rw [finiteVolumeShellMoment, hi, hr, hFinal, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
      externalCovarianceFunctional_colourLinear_naturality, hD]
  rw [hRead, hmsosSampledSelectedMap]
  change ExteriorAlgebra.map s (_ * bilinearExp 2 (Matrix.diagonal k)) = _
  rw [map_mul, hMoment, hQuad]
  congr 1
  dsimp only [s]
  rw [sampledSelected_map_exp, stoppedBilinearExp_eq_exp, finiteVolume_exp_eq_nilpotent_exp]
  exact ⟨_, bilinearForm_pow_eq_zero _⟩

set_option backward.isDefEq.respectTransparency false in
/-- Discharge the `terminalTransport` field of the sourced Gaussian prefix.
The dimension cast and frame are exactly those of the moving torus
polynomial (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledTerminalTransport_of_numberedFrame {d n : ℕ}
    (h : d = n + 2) (e : GeneratorSpace (n + 2) ≃ₗ[ℂ] GeneratorSpace (n + 2))
    (G : HmsosCanonicalSampledSourcePrefix d n) (S : HmsosCanonicalSampledSplitGaussian n)
    (H : HmsosCanonicalSampledTerminalFrameInputs G S (hmsosSampledGaussianFrame h e)) :
    let split (U : Algebra d) :=
      ExteriorAlgebra.map (firstStepJointGeneratorSplit n 2)
        (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h) U))
    ∀ U, S.selectedReadout G.J (externalCovarianceFunctional (S.covariance G.J) (split U)) =
      finiteVolumeShellMoment G.covariance G.integrated G.retained U * NormedSpace.exp G.quadratic := by
  intro split U
  simpa only [hmsosSampledGaussianFrame_apply, split] using
    hmsosCanonicalSampledTerminalTransport_of_frame G S _ H U

/-- With the two selected modes rescaled from `√Z` units to `√N` units,
the Berezin Jacobian is exactly `(Z/N)^2`. This applies to every terminal
polynomial, including at a singular twist (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledTerminal_berezin_eq_rescale_of_sq
    (Z N t : ℂ) (hZ : Z ≠ 0) (hN : N ≠ 0) (ht : t ^ 2 = N / Z) (U : Algebra 2) :
    berezin 2 U = (Z / N) ^ 2 *
      berezin 2 (ExteriorAlgebra.map (t • (LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2)) U) := by
  rw [diracBerezin_map_linear, map_smul, LinearMap.toMatrix_id, Matrix.det_smul, Matrix.det_one,
    mul_one, Fintype.card_fin]
  norm_num only
  rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht, ← mul_assoc, ← mul_pow]
  rw [div_mul_div_comm, mul_comm N Z, div_self (mul_ne_zero hZ hN), one_pow, one_mul]

end TiltedIsing.Impl.Transfer
