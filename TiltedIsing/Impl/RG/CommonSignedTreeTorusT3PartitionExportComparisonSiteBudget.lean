-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceStoppedSelection

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8SiteBudget

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51 PhysicalT3Successor

/-- Combine the pressure floor and the native stencil floor on a stopped
selection whose principal and comparison guards have already been chosen. -/
theorem s8Stopped_siteBudgetWithStencil_of_pressureCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (p : {x : ℝ // 0 < x}) {N : ℕ} {lo : ℝ} {hlo : 0 < lo}
    (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
    (hFree : ∀ i : W.weights, p.val ≤ freeDimerPressure i.val)
    (hcd : S.cd.val ≤ F.D.c₀) (hcdp : S.cd.val ≤ (3 * p.val / 32) * F.D.c₀)
    (M σ : ℝ) (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hσp : σ ≤ p.val / 4) :
    ∃ B > (0 : ℝ), ∀ᶠ β : ℝ in atTop, ∀ _ : β ∈ (F.D.slice β).betaRange,
      ∃ Nsite : ℕ, ∀ Nseed, max N Nsite ≤ Nseed →
        UVSectionLongNativeSeedFloor Nsite Nseed ∧
        ∀ x : S8ReceiverTuple S Nseed β,
          UVSectionLongNativeSiteBudget (s8DatumOfTuple S x) (p.val / 16) M σ B ∧
          UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo (p.val / 16)
            S.H.property hlo (by positivity [p.property]) := by
  obtain ⟨Nlo, hNlo⟩ := exists_nat_ge (lo / (S.s.val / 2))
  obtain ⟨B, hB, hSite⟩ :=
    s8Selection_nativeSiteBudget_afterPressureFloor S hL hP N p.property hM hσ hσp hFree hcd hcdp
  refine ⟨B, hB, ?_⟩
  filter_upwards [hSite] with β hSite
  intro hβ
  obtain ⟨Npressure, hBudget⟩ := hSite hβ
  have hSize : lo ≤ ((max Npressure Nlo : ℕ) : ℝ) * (S.s.val / 2) :=
    (div_le_iff₀ (half_pos S.s.property)).mp
      (hNlo.trans (by exact_mod_cast le_max_right Npressure Nlo))
  refine ⟨max Npressure Nlo, fun Nseed hSeed => ⟨(le_max_right ..).trans hSeed, ?_⟩⟩
  have hOld : max N Npressure ≤ Nseed :=
    (max_le_max le_rfl (le_max_left ..)).trans hSeed
  intro x
  exact ⟨(hBudget Nseed hOld).2 x, s8DatumOfTuple_longNativeStencilCaps hStopped hSize x⟩

end TiltedIsing.Impl.RG.Packet3
