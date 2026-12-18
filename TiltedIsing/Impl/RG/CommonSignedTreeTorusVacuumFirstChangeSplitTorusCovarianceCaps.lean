-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeStencilSpectralMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusSupportLine
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumWeightedNativeRows
import Mathlib.Tactic

/-! # Common spectral and supported line caps for the absorbed torus covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ENNReal

/-- The area of the moving low-pass support and of the bare zero
neighborhoods supplies a common small remainder for the original
torus stencil, at either absorbed cutoff. -/
theorem physicalVacuumTorusStencil_selectCap_of_supportBound
    {B H lo η : ℝ} (hB : 0 < B) (hH : 0 < H) (hlo : 0 < lo) (hη : 0 < η) :
    ∃ cap > 0,
      ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∃ M > 0, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
        (w : LiquidHoneycombWeights)
        (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
        S.family.source.chart = kasteleynFamilyChart w →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol w →
        firstStepFamilyMovingSupportConstant S.family.source ≤ B →
        S.family.s₀ = s → S2PhysicalChart S.family S.member O →
        (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
        rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ) * (s.val / 2) →
        ∀ j : Fin 2,
        let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
        let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
        let point := torusFirstStepActualModeMomentum G.twist
        let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
        ((N : ℝ)⁻¹ * ∑ χ : χs, ‖m (point χ)‖) ≤ M ∧
        ((N : ℝ)⁻¹ * ∑ χ : χs, ‖kasteleynSymbol w (point χ) * m (point χ) - 1‖) ≤ (η/4)^2 := by
  obtain ⟨cap₀,hcap₀,I,E,hI,hE,hchart⟩ := physicalTorusUVNativeBudgets_of_supportBound B hB
  let D := Real.sqrt 2 * (I+B)
  let a := 2*D*lo
  let L := 4 * (4 / (H⁻¹)^2) * (2*H/Real.pi+a⁻¹)^2 * D^2
  have hD : 0 < D := by unfold D; positivity
  have hL : 0 < L := by unfold L a; positivity
  let cap := min (min cap₀ (Real.pi/(2*B))) (η/(4*Real.sqrt L))
  have hcap : 0 < cap := lt_min (lt_min hcap₀ (by positivity)) (by positivity)
  refine ⟨cap,hcap,?_⟩
  intro C s hs
  obtain ⟨M,_,hM,_,hchart⟩ := hchart C s (hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
  refine ⟨M,hM,?_⟩
  intro T G S O w K hW hmu hB' hFs hO hK hshape hN j m χs point N
  obtain ⟨hmap,hdiff,hcapD,hcapJ,hcaps⟩ := hchart w S.family S.member O K hW hB' hFs hO hK
  have hsO : O.shell.dStar.val = s.val := congrArg Subtype.val (hO.1.trans hFs)
  have hcard : Fintype.card χs = N := by
    unfold χs N
    rw [AddChar.card_eq]
    exact Fintype.card_congr (torusFirstStepModeQuotientEquiv T).symm.toEquiv
  have hNpos : 0 < (N : ℝ) := by
    unfold N
    exact Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · calc
      _ ≤ (N : ℝ)⁻¹ * ∑ _ : χs, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => (hcaps j).1 _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc,
        inv_mul_cancel₀ hNpos.ne', one_mul]
  · let R := D*s.val
    have hR : 0 < R := mul_pos hD s.property
    have ha : 0 < a := by unfold a; positivity
    have hR₁ : Real.sqrt 2 * I * O.shell.dStar.val ≤ R := by
      rw [hsO]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB.le)
        (Real.sqrt_nonneg _)) s.property.le
    have hsmall : B * s.val < Real.pi := by
      have hx := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
        (hs.trans ((min_le_left _ _).trans (min_le_right _ _)))
      linarith [Real.pi_pos]
    have hroots (fl : Fin 2) :
        momentumNorm (physicalTorusChartDifference (if fl = 0 then liquidRootPlus w else liquidRootMinus w)
          (O.shell.p fl)) ≤ R := by
      have hσ : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ B*s.val := by
        rw [hFs]
        exact mul_le_mul_of_nonneg_right hB' s.property.le
      have h := physicalVacuumFirstChange_bareZeroDisplacement_le S.family S.member O hO
        w hW (B*s.val) hsmall hσ fl
      refine h.trans ?_
      change Real.sqrt 2 * (B*s.val) ≤ Real.sqrt 2 * (I+B)*s.val
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hI.le) s.property.le) (Real.sqrt_nonneg _)
    have hsize : a ≤ (T.scale : ℝ)*R := by
      calc _ ≤ 2*D*((T.scale : ℝ)*(s.val/2)) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
           _ = _ := by unfold R; ring
    have hmass := physicalVacuumFirstChange_stencilRemainder_gridMass_le G S O hO H a I E R
      hH ha hI hE.le hR hshape hmap hdiff hcapD hcapJ hsize j
      (physicalVacuumFirstChange_stencilRemainder_chartSupport S.family S.member O w hmu
        I R hI hmap hR₁ (by simpa using hroots 0)
        (by simpa using hroots 1) j)
    dsimp only at hmass
    rw [hmu, Fintype.card_congr (torusFirstStepModeQuotientEquiv T).symm.toEquiv] at hmass
    refine hmass.trans ?_
    have hq : Real.sqrt L * s.val ≤ η/4 := by
      have h := (le_div_iff₀ (show 0 < 4*Real.sqrt L by positivity)).mp (hs.trans (min_le_right _ _))
      nlinarith only [h]
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg L) s.property.le) hq 2
    rw [mul_pow, Real.sq_sqrt hL.le] at hsq
    exact le_of_eq (by unfold R L; rw [mul_pow]; ring) |>.trans hsq

/-- A shortest-quotient line uses the same uniform weighted lattice mass
as the native Fourier periodization. The factor (4e^4) is the deleted-slot
price and the factor two counts the two Wick orientations. -/
theorem vacuumTorusRootLine_row_le_of_weightedMass
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (hC : ∀ i k, HasSum (physicalVacuumNativeSiteImage S O j (rgBerezinCoordinateIndex T i).out
      (rgBerezinCoordinateIndex T k).out) (C i k))
    {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : let f (d : HexCoord) := firstIntegrationSpatialWeight b d *
          ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
      Summable f ∧ (∑' d, f d) ≤ M) :
    ∀ x, (∑' z, ENNReal.ofReal (4*Real.exp 4) * (2*vacuumTorusSelectedSupportLine T a C x z)) ≤
      ENNReal.ofReal (32 * Real.exp 4 * M) := by
  intro x
  have hle (d : HexCoord) :
      firstIntegrationSpatialWeight a d * ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖ ≤
        firstIntegrationSpatialWeight b d * ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖ :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))) (norm_nonneg _)
  have hs := h.1.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hle
  have hsum := vacuumTorusSelectedSupportLine_row_le_of_periodization S O j C hC ha
    ⟨hs,(hs.tsum_le_tsum hle h.1).trans h.2⟩ x
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum bot_le) bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3

