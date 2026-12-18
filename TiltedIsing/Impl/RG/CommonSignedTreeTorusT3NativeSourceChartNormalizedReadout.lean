-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedOrderBridge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartSummedCarry
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # The carried chart reads the normalized prepared moment -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- Read the carried positive-degree chart through the actual prepared
normalization. The scalar logarithm retains its independent series and
the carried localization is subtracted in the entering units. -/
theorem physicalT3PreparedStep_carriedChart_eq_normalized_sub_of_sampledSums
    (k : ℕ) (P₀ P₁ W : Algebra G.modes) (z₀ zΔ : ℂ)
    (hP₀ : IsNilpotent P₀) (hP₁ : IsNilpotent P₁) (hW : IsNilpotent W)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (cap : ℕ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (ψ : JetLeg → (ℤ × ℤ) ⧸ Γ → GeneratorSpace G.modes)
    (orders : ℕ → SourcedJetChart Γ) (loc : SourcedJetChart Γ) :
    let H := physicalT3HybridSampledShells G A u
    let L₀ := H.logOrder k P₀
    let dif r := H.logOrder k P₁ (r + 1) - L₀ (r + 1)
    let vac r := grassmannScalarPart G.modes (dif r)
    let ret r := dif r - vac r • 1
    let read := sourcedJetChartPolynomial Γ e κ ρ (s / 2) cap ψ
    Summable (fun r => ‖L₀ r‖) → HasSum L₀ (z₀ • 1 + W) →
    Summable (fun r => ‖vac r‖) → HasSum vac zΔ →
    Summable (fun r => ‖ret r‖) → Summable orders →
    (∀ r, ret r = read (orders r)) →
    let M₀ := physicalT3PreparedStep G A u k P₀
    let M₁ := physicalT3PreparedStep G A u k P₁
    let normalized (M : Algebra G.modes) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes M)⁻¹ • M)
    grassmannScalarPart G.modes M₀ ≠ 0 ∧ grassmannScalarPart G.modes M₁ ≠ 0 ∧
      normalized M₁ - normalized M₀ - sourcedJetChartPolynomial Γ e κ ρ s cap ψ loc =
        read ((∑' r, orders r) - sourcedJetHalfCarry Γ e 2 κ ρ s hκ hρ hs loc) := by
  intro H L₀ dif vac ret read h₀ h₀sum hVac hVacSum hRet hOrders hRead M₀ M₁ normalized
  let Δ := read (∑' r, orders r)
  have hRetSum : HasSum ret Δ := by
    apply sourcedJetChartPolynomial_hasSum_centeredOrders_of_summable
      Γ e κ ρ (s / 2) cap ψ orders hOrders dif
    intro r
    exact eq_add_of_sub_eq (hRead r)
  have hWscalar : grassmannScalarPart G.modes W = 0 := by
    rw [grassmannScalarPart_eq_augmentation]
    exact (hW.map (ExteriorAlgebra.algebraMapInv : Algebra G.modes →ₐ[ℂ] ℂ)).eq_zero
  have hΔscalar : grassmannScalarPart G.modes Δ = 0 :=
    sourcedJetChartPolynomial_scalarPart_eq_zero Γ e κ ρ (s / 2) cap ψ _
  have hAug : ExteriorAlgebra.algebraMapInv (W + Δ) = (0 : ℂ) := by
    change (ExteriorAlgebra.algebraMapInv : Algebra G.modes →ₐ[ℂ] ℂ).toLinearMap (W + Δ) = 0
    rw [← grassmannScalarPart_eq_augmentation, map_add, hWscalar, hΔscalar, add_zero]
  have hWΔ : IsNilpotent (W + Δ) :=
    ⟨_, Impl.Reference.ExteriorNilpotent.pow_finrank_succ_eq_zero hAug⟩
  obtain ⟨hM₀, hM₁, hDiff⟩ := physicalT3PreparedStep_centered_connected_eq_of_sampledSums
    G A u k P₀ P₁ W Δ z₀ zΔ hP₀ hP₁ hW hWΔ h₀ h₀sum hVac hVacSum hRet hRetSum
  refine ⟨hM₀, hM₁, ?_⟩
  change normalized M₁ - normalized M₀ = Δ at hDiff
  rw [hDiff]
  have hReadTsum := sourcedJetChartPolynomial_tsum Γ e κ ρ (s / 2) cap ψ orders hOrders
  have hCarry := sourcedJetChartPolynomial_tsum_sub_halfCarry Γ e κ ρ s hκ hρ hs cap ψ
    orders hOrders loc
  exact (congrArg (fun z => z - sourcedJetChartPolynomial Γ e κ ρ s cap ψ loc)
    hReadTsum.symm).trans hCarry.symm

end TiltedIsing.Impl.RG.Packet3
