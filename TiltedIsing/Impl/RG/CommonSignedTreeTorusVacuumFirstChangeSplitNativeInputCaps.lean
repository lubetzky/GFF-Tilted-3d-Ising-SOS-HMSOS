-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPeriodization
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportLine
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusCovarianceCaps
import Mathlib.Tactic

/-! # Common torus covariance inputs for the split vacuum bounds -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped ENNReal

/-- Select the periodization and the spectral and weighted line caps
together on a common moving scale. The constants work for either
cutoff, any compatible lifted positions, and every twist. -/
theorem physicalVacuumNativeTorus_inputs_of_supportBound
    {B H lo η : ℝ} (hB : 0 < B) (hH : 0 < H) (hlo : 0 < lo) (hη : 0 < η) :
    ∃ cap > 0,
    ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
    ∃ M L b : ℝ, 0 < M ∧ 0 < L ∧ 0 < b ∧
    ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
      (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
      (hangle : d ≤ liquidRootAngle₁ w / 4)
      (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
      S.family.source.chart = kasteleynFamilyChart w →
      (sourceFastSetup S.family S.member).mu = kasteleynSymbol w →
      firstStepFamilyMovingSupportConstant S.family.source ≤ B →
      S.family.s₀ = s → S2PhysicalChart S.family S.member O →
      (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
      firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d →
      d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi →
      ∀ (cut : TorusFirstStepCutoff), cut.cutoff = firstParametersCutoff w d hd hangle →
      6*d < ‖liquidRootPlus w - liquidRootMinus w‖ →
      rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ) * (s.val / 2) →
      ∀ (r : ℝ), r ≠ 0 → ∀ j : Fin 2,
        let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
        let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
        let point := torusFirstStepActualModeMomentum G.twist
        let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
        let Cov := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
        let mass (d : HexCoord) := firstIntegrationSpatialWeight b d *
          ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
        (((N : ℝ)⁻¹ * ∑ χ : χs, ‖m (point χ)‖) ≤ M ∧
          ((N : ℝ)⁻¹ * ∑ χ : χs, ‖kasteleynSymbol w (point χ) * m (point χ) - 1‖) ≤ (η/4)^2) ∧
        (∀ (i k : Fin N) (x z : HexCoord),
          (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
          (z : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
          Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j x z γ‖) ∧
            HasSum (physicalVacuumNativeSiteImage S O j x z) (Cov i k)) ∧
        (Summable mass ∧ (∑' d, mass d) ≤ L) ∧
        (∀ α : ℝ, 0 ≤ α → α ≤ b → ∀ x,
          (∑' y, ENNReal.ofReal (4*Real.exp 4) * (2*vacuumTorusSelectedSupportLine T α Cov x y)) ≤
            ENNReal.ofReal (32*Real.exp 4*L)) ∧
        ∀ x, (∑' y, vacuumShortSupportLine T mass x y) ≤ ENNReal.ofReal (4*L) := by
  obtain ⟨cp,hcp,hPeriod⟩ := physicalVacuumNativeSiteImage_hasSum_of_supportBound B hB
  obtain ⟨cs,hcs,hSpectral⟩ := physicalVacuumTorusStencil_selectCap_of_supportBound hB hH hlo hη
  obtain ⟨cw,hcw,hWeight⟩ := physicalVacuumNativeLatticeRows_weightedMass_of_supportBound B hB
  refine ⟨min cp (min cs cw),lt_min hcp (lt_min hcs hcw),?_⟩
  intro C s hs
  obtain ⟨M,hM,hSpec⟩ := hSpectral C s (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨b,L,hb,hL,hMass⟩ := hWeight C s (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨M,L,b,hM,hL,hb,?_⟩
  intro T G S O w d hd hangle K hw hmu hB' hFs hO hK hd₀ hinside cut hcut hsep hShape hN
    r hr j m χs point N Cov mass
  have hFourier := hPeriod s (hs.trans (min_le_left _ _)) G S O w d hd hangle
    hw hB' hFs hO hd₀ hinside cut hcut hsep r hr j
  have hWeighted := hMass w S.family S.member O K hw hB' hFs hO hK j
  refine ⟨hSpec G S O w K hw hmu hB' hFs hO hK hShape hN j, hFourier, hWeighted,?_,?_⟩
  · intro α hα hαb
    exact vacuumTorusRootLine_row_le_of_weightedMass S O j Cov
      (fun i k => (hFourier i k _ _ (Quotient.out_eq _) (Quotient.out_eq _)).2) hα hαb hWeighted
  · intro x
    exact (vacuumShortSupportLine_row_le T mass (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      hWeighted.1 x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hWeighted.2 (by norm_num)))

end TiltedIsing.Impl.RG.Packet3

