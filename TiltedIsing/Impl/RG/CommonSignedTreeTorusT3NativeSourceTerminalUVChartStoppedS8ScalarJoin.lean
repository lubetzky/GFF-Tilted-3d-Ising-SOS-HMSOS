-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartCarriedVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridTwoSlotPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8CarriedScalarCost
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8RegularScalar

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach InnerProductSpace

private theorem centeredTwoSlotSum_eq_diag_of_summable
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    {E : Finset CoefficientRgEdge}
    (W : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw) (j : ℕ) (X : CoefficientRgFiniteSource E) :
    let pin Y := physicalT3HybridPreparedTwoSlot G A j (W j) (δ j Y)
    let H := physicalT3HybridSampledShells G A u
    let row r := grassmannScalarPart G.modes (H.logOrder j (pin X) (r + 1) -
      H.logOrder j (pin 0) (r + 1))
    Summable row → (∑' r, row r) = physicalT3NativeTwoSlotDiag G A u W δ j X := by
  intro pin H row hRows
  let f r := physicalT3PreparedVacuumOrder G A u (pin X) j r -
    physicalT3PreparedVacuumOrder G A u (pin 0) j r
  have h₀ : f 0 = 0 := by
    simp only [f, physicalT3PreparedVacuumOrder, firstSourceOrdinaryLogCoefficient,
      Nat.zero_add, Finset.range_one, Finset.erase_singleton, Finset.sum_empty, sub_self]
  have hNext (r : ℕ) : row r = f (r + 1) := by
    simp only [row, H, map_sub, physicalT3PreparedVacuumOrder_eq_sampledLogScalar, f]
  have hTail : Summable (fun r : ℕ => f (r + 1)) := hRows.congr hNext
  change _ = ∑' r, f r
  calc
    _ = ∑' r, f (r + 1) := tsum_congr hNext
    _ = ∑' r, f r := by
      have hx := tsum_eq_zero_add' hTail
      rw [h₀, zero_add] at hx
      exact hx.symm

/-- Add the carried chart comparison to the winding comparison of the
periodized two-slot input. The output is the signed scalar estimate on
the actual regular prepared inputs, including shell zero. -/
theorem physicalT3_centeredRegularSeries_sub_le_of_carriedCharts_and_twoSlotWinding
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (k : ℕ) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw) (X : CoefficientRgFiniteSource E)
    (κ ρ cg point integral : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hcg : 0 < cg)
    (hp : 0 < point) (hi : 0 < integral) (hReserve : 4 * ((5 / 4) * Real.sqrt cg / ρ) ≤ 1)
    {m n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T))
    (g : Fin 2 → ℝ × ℝ → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    let s := infraredScale D.shell k
    let prep Y := physicalT3NativeRegularPrepared G A u (UV Y) k
    let pin Y := physicalT3HybridPreparedTwoSlot G A k (W k) (δ k Y)
    let P b x := if b then prep (if x then X else 0) else pin (if x then X else 0)
    let H := physicalT3HybridSampledShells G A u
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    (∀ i, H.eigenvalue k i = g (G.grid i).1 (finiteVolumeBBFGridMomentum Γ τ (G.grid i))) →
    ∀ {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
      (l r : JetLeg × ((ℤ × ℤ) ⧸ Γ) → B),
    (∀ a b, J a b = ⟪l a, r b⟫_ℂ) → (∀ a, ‖l a‖ ≤ 1) → (∀ b, ‖r b‖ ≤ 1) →
    (∀ a b t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ point) →
    (∀ a b, s ^ 2 * (∑ t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ integral) →
    ∀ (e : Fin m → (ℤ × ℤ) ⧸ Γ) (U : Bool → FiniteVolumeJetChart Γ) (V : Bool → SourcedJetChart Γ),
    (∀ b, WitnessGridChartBalanced (U b)) →
    (∀ b n (a : Fin (n + 2) → JetLeg) x, ¬Even (n + 2) →
      sourcedJetChartDecode Γ e 2 κ ρ s (V b) n a x = 0) →
    let wave (a : JetLeg) x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) a.1 a.2 x
    let bulk b := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ s (U b)
    let project := ExteriorAlgebra.map (G.projection D k)
    (∀ b x, project (P b x) = project (bulk b + sourcedJetChartPolynomial Γ e κ ρ s
      (2 * G.modes) wave (if x then V b else 0))) →
    point * (s ^ 2 * (‖V true‖ + ‖V false‖)) + integral * (‖U true‖ + ‖U false‖) ≤ 1 →
    let centered b r := grassmannScalarPart G.modes
      (H.logOrder k (P b true) (r + 1) - H.logOrder k (P b false) (r + 1))
    ∀ {M Berr Bbulk rate rateBulk planarCost : ℝ},
    0 ≤ M → 0 ≤ Berr → 0 ≤ Bbulk → 0 ≤ rate → rate ≤ rateBulk →
    let N : ℝ := T.scale
    let growth := (7 / 3 : ℝ) ^ k
    let cost := dyadicSourceTerm (1 / 2) rate (N * D.shell.dStar.val) k
    ‖V true - V false‖ ≤ growth * (Berr * Real.exp (-rate * Real.sqrt (N * s))) →
    ‖U true - U false‖ ≤ Bbulk * Real.exp (-rateBulk * Real.sqrt (N * s)) →
    ‖V false‖ ≤ growth * M →
    Summable (centered true) →
    ∀ bulk : ℂ, ‖physicalT3NativeTwoSlotDiag G A u W δ k X - bulk‖ ≤ planarCost * cost →
    ‖(∑' r, centered true r) - bulk‖ ≤
      (4 * infraredScale D.shell 0 ^ 2 *
        (Berr + integral * Bbulk * (2 * M + Berr)) + planarCost) * cost := by
  intro Γ D τ s prep pin P H J hg B _ _ l r hGram hL hR hPoint hLine e U V
    hBalanced hParity wave bulkRead project hRead hSmall centered
    M Berr Bbulk rate rateBulk planarCost hM hBerr hBbulk hRate hRates N growth cost
    hSource hBulk hPlanar hTrue bulk hWinding
  have hCarry : Summable (fun r => ‖centered true r - centered false r‖) ∧
      ‖∑' r, (centered true r - centered false r)‖ ≤
        4 * (s ^ 2 * ‖V true - V false‖ +
          integral * ‖U true - U false‖ * (s ^ 2 * (‖V true‖ + ‖V false‖))) := physicalT3PreparedStep_centeredVacuumSeries_sub_le_of_carriedCharts
    G A u k P κ ρ cg point integral hκ hρ hcg hp hi hReserve site g hg
    l r hGram hL hR hPoint hLine e U V hBalanced hParity hRead hSmall
  have hTriangle : ‖V true‖ ≤ ‖V false‖ + ‖V true - V false‖ := by
    calc
      _ = ‖(V true - V false) + V false‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans_eq (add_comm _ _)
  have hCarryCost := s8Stopped_carriedScalarCost_le_dyadic D.shell k N
    hM hBerr hBbulk hRate hRates hi.le (norm_nonneg (V false)) (norm_nonneg (V true))
    hSource hBulk hPlanar hTriangle
  have hCentered : Summable (centered false) := by
    simpa only [sub_sub_cancel] using hTrue.sub hCarry.1.of_norm
  have hPin : (∑' r, centered false r) = physicalT3NativeTwoSlotDiag G A u W δ k X :=
    centeredTwoSlotSum_eq_diag_of_summable G A u W δ k X hCentered
  have hEq : (∑' r, (centered true r - centered false r)) =
      (∑' r, centered true r) - ∑' r, centered false r := hTrue.tsum_sub hCentered
  have hCarried := hCarry.2
  rw [hEq, hPin] at hCarried
  calc
    _ ≤ ‖(∑' r, centered true r) - physicalT3NativeTwoSlotDiag G A u W δ k X‖ +
        ‖physicalT3NativeTwoSlotDiag G A u W δ k X - bulk‖ := by
          have h := norm_add_le ((∑' r, centered true r) - physicalT3NativeTwoSlotDiag G A u W δ k X)
            (physicalT3NativeTwoSlotDiag G A u W δ k X - bulk)
          rwa [sub_add_sub_cancel] at h
    _ ≤ _ := (add_le_add (hCarried.trans hCarryCost) hWinding).trans_eq (by rw [add_mul])

end TiltedIsing.Impl.RG.Packet3

end
