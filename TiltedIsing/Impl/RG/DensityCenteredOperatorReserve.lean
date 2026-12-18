-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCenteredNativeShell
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOperatorUniform

/-! # Common spatial and degree reserves for the counted density operators -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Lozenge Packet3

/-- The centered native shell and the counted operator construction use the
same spatial rate and absolute Gram normalization. The endpoint bound and
the stopped member enter after the degree floor. -/
structure Packet8CenteredOperatorReserve (support cap κCap : P188.Pos) where
  κ : P188.Pos
  degreeFloor : P188.Pos
  c₁ : ℝ
  cΓ : ℝ
  C : ℝ
  I : ℝ
  M : ℝ
  spatial_le : κ.val ≤ κCap.val
  line_pos : 0 < c₁
  gram_pos : 0 < cΓ
  moment_pos : 0 < C
  gram_degree : 50 * Real.sqrt cΓ ≤ degreeFloor.val
  shells : ∀ {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (P : P188.Selection F W support), P.s.val ≤ cap.val → Packet8SelectedCausalFlowCapsAlong P →
    P188.Along P fun _ T =>
      ‖T.native.A.symm.toContinuousLinearMap‖ ≤ I ∧
      ‖T.native.A.toContinuousLinearMap‖ ≤ M ∧ T.native.shell.dStar.val ≤ 1 ∧
      ∀ j, SourceRGShellBounds T.native j κ.val c₁ cΓ (T.shells j) ∧
        Nonempty (HmsosSampledCenteredSourceShell T.native j
          (sourceRGShellPairing T.native (T.shells j)) κ.val c₁ cΓ C (max 1 (4 * I)))
  operators : ∀ ρ ≥ degreeFloor.val, ∀ {A : ℝ}, 0 ≤ A → ∃ Cstep ≥ 1,
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ I → D.shell.dStar.val ≤ 1 →
    ∀ {κFlow ρFlow K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
      (max C c₁ / cΓ) * (A * O.dBeta) ≤ 1 / 2 →
      (∀ j, SourceRGShellBounds D j κ.val c₁ cΓ (O.normalizedShells j)) →
      (∀ j, HmsosSampledCenteredSourceShell D j (sourceRGPairing D O.normalizedShells j)
        κ.val c₁ cΓ C (max 1 (4 * I))) →
      (∀ j, let s := infraredScale D.shell j
        let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
        V.FiniteAt κ.val ρ s ∧ (V.normAt κ.val ρ s).toReal ≤ A * O.dBeta) →
      ∀ j, Nonempty (HmsosSampledOneSourceShellOperators D O κ.val ρ Cstep j)

/-- Choose one scale cap and then a degree reserve at any prescribed positive
upper bound on the spatial weight. The enlarged inverse bound allows the
counted operator theorem to use the same centered shells. -/
theorem packet8CenteredOperatorReserve_of_support (support : P188.Pos) :
    ∃ cap : P188.Pos, ∀ κCap : P188.Pos,
      Nonempty (Packet8CenteredOperatorReserve support cap κCap) := by
  obtain ⟨I, M, cap, hI, hM, hcap, hCentered⟩ :=
    packet8NativeCenteredShell_along_withScaleCap support
  obtain ⟨κ₀, hκ₀, hOperators⟩ :=
    hmsosSampledOneSourceShellOperators_uniform_degree_before_endpointBound hM.le hI.le
      (le_max_left 1 (4 * I))
  refine ⟨⟨cap, hcap⟩, fun κCap => ?_⟩
  obtain ⟨κ, c₁, cΓ, C, hκ, hκLe, hc₁, hcΓ, hC, hShells⟩ :=
    hCentered (min κ₀ κCap.val) (lt_min hκ₀ κCap.property)
  obtain ⟨ρ₀, hρ₀, hSolver⟩ := hOperators hκ (hκLe.trans (min_le_left ..))
    (c₁ := c₁) (C := C) hcΓ.le
  let degree := max ρ₀ (50 * Real.sqrt cΓ)
  refine ⟨{
    κ := ⟨κ, hκ⟩
    degreeFloor := ⟨degree, hρ₀.trans_le (le_max_left ..)⟩
    c₁ := c₁
    cΓ := cΓ
    C := C
    I := I
    M := M
    spatial_le := hκLe.trans (min_le_right ..)
    line_pos := hc₁
    gram_pos := hcΓ
    moment_pos := hC
    gram_degree := le_max_right ..
    shells := ?_
    operators := fun ρ hρ => hSolver ρ ((le_max_left ..).trans hρ)
  }⟩
  intro F W P hScale hFlow
  filter_upwards [hShells P hScale hFlow] with β hAt
  intro hb ξ i sites
  obtain ⟨hInv, hForward, hCut, hRows⟩ := hAt hb ξ i sites
  refine ⟨hInv, hForward, hCut, fun j => ?_⟩
  obtain ⟨_, hBounds, ⟨shell⟩⟩ := hRows j
  exact ⟨hBounds, ⟨{ shell with inverse_bound := shell.inverse_bound.trans (le_max_right ..) }⟩⟩

end TiltedIsing.Impl.RG.Weak51
