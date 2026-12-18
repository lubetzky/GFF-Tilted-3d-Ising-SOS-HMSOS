-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredSeedNativeSymbol
public import TiltedIsing.Impl.RG.RouteBReferenceMarkedSeedLabels
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactSupport
import TiltedIsing.Impl.RG.RouteBReferenceSourcePinnedUVSeries

/-! # The shell-zero marked leaf invariant on the restored compact run -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow.TwoRun

/-- On the conserving adapted band, the restored compact seed uses the signed
native position labels, with the calibrated edge source factor at each chirality.
The same invariant serves the proper unary term and the positive Wick orders. -/
theorem routeBRestoredInitialOrdinaryQuartic_markedSeed_leafInvariant_of_viaUV
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (e : Fin 3) (hb : 0 < b) (hbπ : 2*b < Real.pi)
    {κ ρ σ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hσ : 0 < σ)
    (J : JetKernel (physicalKernelChart A false).p) (hJ : J.FiniteAt κ ρ σ)
    (hNeutral : J.ReferenceFlavorNeutral) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let width := packet7InitialRadius D / 2
    let w (χ : Bool) : ℤˣ := if χ then 1 else -1
    let weight (χ : Bool) := -c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
      Weak51.packet9InitialDensity D g (w χ)
    (∀ f hf χ β r, ∀ᵐ x ∂(V f 1 hf χ β r).variation, x (.inl ⟨0, by omega⟩) = 0) →
    (∀ f hf χ β r E, MeasurableSet E → Weak51.FiniteWindow.ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < width * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 M r χ β (.inl ⟨0, by omega⟩) E) (V f 1 hf χ β r E)) →
    (∀ χ, (markedUVRead D (markedUVBare D (w χ))).normAt 0 1 (infraredScale D.shell 0) < ⊤) →
    (∀ χ, (∑' r : ℕ, (markedUVRead D (markedUVOrderMeasures D (w χ)
      ((g : ℂ) / (packet7C3Parameters D).discriminant) r)).normAt 0 1 (infraredScale D.shell 0)) < ⊤) →
    (∀ n a x, HasSum (fun t : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] n a x)
      (J.value n a x)) →
    let I := Bool × MarkedUVPositionIndex 1
    let deg (l : I) := (markedUVPositionLabels D (w l.1)).degree 1 l.2
    let col (l : I) := (markedUVPositionLabels D (w l.1)).colors 1 l.2
    let dirs (l : I) := (markedUVPositionLabels D (w l.1)).directions 1 l.2
    let U (l : I) := (weight l.1 * (nativeDivisor D g 0)⁻¹^(deg l/2)) •
      (markedUVPositionSeed D g (w l.1) 1 l.2).map (fermionRestrict (deg l) 1)
    PlaneLeafSymbolInv D deg col dirs U 0 (fun d => (packet7C3SeedPhysicalFactor D d : ℂ)) J := by
  intro D X width w weight hPin hVia hBare hOrd hJsum
  have hMass (χ : Bool) (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) :
      (∑' r : ℕ, (markedUVPositionSeed D g (w χ) 1 (Sum.inr ⟨⟨f, hf⟩, r, β⟩)).variation univ) ≠ ⊤ := by
    let a := fun _ : Fin 1 => decide (w χ = 1)
    let u := (g : ℂ) / (packet7C3Parameters D).discriminant
    obtain ⟨M, _, hPos, _, _, hSum⟩ :=
      routeB_sourcePinnedUVSeries_of_viaUV D V (w χ) g f hf β
        (fun r E hE => hVia f hf.1 a β (r+1) E hE) (hPin f hf.1 a β 0)
        (hfin f 1 hf.1 a β)
    have hTail : (∑' r : ℕ, (u^(r+1) • M (r+1)).variation univ) ≠ ⊤ := by
      rw [tsum_eq_zero_add' ENNReal.summable] at hSum
      exact (ENNReal.add_ne_top.mp hSum).2
    have hEq :
        (∑' r : ℕ, (markedUVPositionSeed D g (w χ) 1 (Sum.inr ⟨⟨f, hf⟩, r, β⟩)).variation univ) =
        ‖markedUVSeedSourceFactor D‖ₑ * ∑' r : ℕ, (u^(r+1) • M (r+1)).variation univ := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun r => ?_
      rw [markedUVPositionSeed_inr_eq, markedUVOrderMeasures_of_pos D (w χ) _ r f hf β, ← hPos r]
      change ((u^(r+1) * markedUVSeedSourceFactor D) • M (r+1)).variation univ = _
      rw [mul_comm (u^(r+1)), ← smul_smul]
      simp only [VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def,
        enorm_eq_nnnorm, smul_eq_mul]
    rw [hEq]
    exact ENNReal.mul_ne_top enorm_ne_top hTail
  refine routeB_markedSeed_leafInvariant_of_weighted_symbol D g J w weight
    hBare hOrd hMass hNeutral ?_
  intro n a q hq hCons hEven hCharge
  have hRad (i : Fin (n+2)) : ‖q i‖ ≤ jetEnlargedSamplingRadius D 0 :=
    (norm_le_momentumNorm_marked (q i)).trans
      (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D 0 _ (hq i)).le
  have hQ := jetQuasiMomentum_eq_zero_of_conserved D a q hCharge hCons
  have hF := referenceWordMomentum_eq_zero_of_flavorNeutral D.shell.p
    (fun i => (a i, JetMultiIndex.zero)) hCharge
  have hh := routeBRestoredInitialOrdinaryQuartic_zeroTransferSeed_symbol_of_viaUV A b g c V hfin e
    n a q ⟨by omega, hEven, infraredBalanced_of_flavorCharge_zero a hCharge⟩ hb hbπ hκ hρ hσ
  refine (hh hRad hQ hF (hPin (n+2) (by omega)) (hVia (n+2) (by omega))
    (fun χ => hBare (χ 0)) (fun χ => hOrd (χ 0)) J hJ hJsum).trans ?_
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (by intro χ; rfl)

end TiltedIsing.Impl.RG.Packet3
