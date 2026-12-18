-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBareSeedFourier
public import TiltedIsing.Impl.RG.RouteBReferencePositiveSeedFourier
import TiltedIsing.Impl.Reference.W4MarkedLabelSum
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart

/-! # The native marked symbol from the compact field-pinned UV coefficients -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow

/-- Testing the signed compact UV series at zero transfer gives the symbol of
the actual marked seed in native units. The positive orders use the UV-first
identification and the bare term uses the signed local atom of that selection. -/
theorem routeB_summedSeedFourier_eq_markedUVRaw_of_viaUV
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders) (w : ℤˣ) (g : ℂ)
    (n : ℕ) (a : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ)
    (hdegree : 2 ≤ n+2 ∧ Even (n+2) ∧ InfraredBalancedLabels a)
    (hcharge : jetWordMomentum D.shell.p (fun i => (a i, JetMultiIndex.zero)) = 0)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius D 0) (hzero : jetQuasiMomentum a q = 0) :
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    let width := packet7InitialRadius D / 2
    let u := g / ((packet7C3Parameters D).discriminant : ℂ)
    (∀ β r E, MeasurableSet E → ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < width * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 M r χ β (.inl 0) E) (V (n+2) 1 hdegree.1 χ β r E)) →
    (markedUVRead D (markedUVBare D w)).normAt 0 1 (infraredScale D.shell 0) < ⊤ →
    (∑' r : ℕ, (markedUVRead D (markedUVOrderMeasures D w u r)).normAt 0 1
      (infraredScale D.shell 0)) < ⊤ →
    ∀ (hMass : ∀ β, (∑' r, (u^r • V (n+2) 1 hdegree.1 χ β r).variation univ) ≠ ⊤),
    (markedUVRaw D g w).symbol (n+1) a q =
      (packet7C3SeedPhysicalFactor D (n+2) : ℂ) *
        ∑ π : Equiv.Perm (Fin (n+2)), (π.sign : ℂ) * (markedUVSeedSourceFactor D *
          ∫ᵛ x, planeOrdinaryPhase D (a ∘ π) (q ∘ π) (fermionRestrict (n+2) 1 x)
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_sumCoefficients
              (fun r => u^r • V (n+2) 1 hdegree.1 χ
                (packet7C3SeedLabelEquiv D (n+2) (fun i => referenceTorus_jetToLabel (a (π i)))) r)
              (hMass _)]) := by
  intro χ width u hVia hBare hOrd hMass
  let β (π : Equiv.Perm (Fin (n+2))) :=
    packet7C3SeedLabelEquiv D (n+2) (fun i => referenceTorus_jetToLabel (a (π i)))
  let F (π : Equiv.Perm (Fin (n+2))) (x : (Fin (n+2) ⊕ Fin 1) → ℝ × ℝ) :=
    planeOrdinaryPhase D (a ∘ π) (q ∘ π) (fermionRestrict (n+2) 1 x)
  let μ (π : Equiv.Perm (Fin (n+2))) (r : ℕ) := u^r • V (n+2) 1 hdegree.1 χ (β π) r
  let C := ContinuousLinearMap.mul ℝ ℂ
  let γ := markedUVSeedSourceFactor D
  let d := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
  let S (r : ℕ) := d * ∑ π, (π.sign : ℂ) * (γ * ∫ᵛ x, F π x ∂[C; μ π r])
  have hS (π : Equiv.Perm (Fin (n+2))) :=
    packet7C3Seed_test_hasSum (μ π) (hMass (β π)) (F π)
      ((measurable_planeOrdinaryPhase D _ _).comp (measurable_fermionRestrict _ _))
      (ne_top_of_le_ne_top (hMass (β π)) (ENNReal.tsum_le_tsum fun r => by
        rw [← lintegral_one]
        apply lintegral_mono
        intro x
        change ‖F π x‖ₑ ≤ (1 : ℝ≥0∞)
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (norm_planeOrdinaryPhase_le D (a ∘ π) (q ∘ π) (fermionRestrict _ _ x))))
  have hSum := (hasSum_sum (s := Finset.univ) (fun π _ =>
    ((hS π).mul_left γ).mul_left (π.sign : ℂ))).mul_left d
  have hZero : (markedUVRead D (markedUVBare D w)).symbol (n+1) a q = S 0 := by
    simpa only [S, μ, pow_zero, one_smul] using
      routeB_bareSeedFourier_eq_markedBare_of_viaUV D V w (n+1) a q hdegree hcharge hq hzero
        (fun b E hE => hVia b 0 E hE)
  have hPos (r : ℕ) : (markedUVRead D (markedUVOrderMeasures D w u r)).symbol (n+1) a q =
      S (r+1) :=
    routeB_positiveSeedFourier_eq_markedOrder_of_fieldPinned D V w u r (n+1) a q
      hdegree hcharge hq hzero (fun b =>
        routeB_fieldPinnedOrders_eq_map_of_viaUV D V w (n+2) ⟨hdegree.1,hdegree.2.1⟩ b
          (fun k E hE => hVia b (k+1) E hE) r)
  have hNorm : (JetKernel.tsum fun r => markedUVRead D (markedUVOrderMeasures D w u r)).FiniteAt
      0 1 (infraredScale D.shell 0) := (JetKernel.tsum_normAt_le _ 0 1 _).trans_lt hOrd
  have hs : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
  rw [markedUVRaw_eq_bare_add, JetKernel.FiniteAt.symbol_add hBare hNorm le_rfl one_pos hs n a q,
    JetKernel.symbol_tsum_of_sum_normAt_lt_top _ le_rfl one_pos hs hOrd n a q, hZero]
  simp_rw [hPos]
  rw [← tsum_eq_zero_add' (f := S) ((summable_nat_add_iff 1).mpr hSum.summable)]
  exact hSum.tsum_eq

end TiltedIsing.Impl.RG.Packet3
