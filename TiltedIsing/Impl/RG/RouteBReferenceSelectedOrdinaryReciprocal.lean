-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import all TiltedIsing.Impl.RG.RouteBReferenceSelectedFourierGuards
import all TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
import all TiltedIsing.Impl.RG.RouteBReferenceCompactDiagonalZero
import TiltedIsing.Impl.RG.DensitySampledSelectedBounds
import TiltedIsing.Impl.RG.DensitySampledHistoryDisc
import TiltedIsing.Impl.RG.RouteBReferenceBulkSupport
import TiltedIsing.Impl.RG.RouteBReferenceLowOrderAgreement
import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import Mathlib.Tactic

/-! # Selected ordinary Fourier support on the sign-corrected prefix -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- On a common selected disc, the ordinary prepared input of the actual all-order reference
prefix has zero Fourier sum at every nonzero reciprocal transfer in the entering band.
The support and finite norm come from the same sampled bulk history. -/
theorem packet9RouteB_selectedOrdinaryReciprocal_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ band : ℝ, 0 < band → 2*band < Real.pi →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
        ∀ (j n : ℕ) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ),
          (∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell j) →
          let total := ∑ l, infraredPhysicalMomenta D.shell.p α u l
          InfraredReciprocalMomentum total → total ≠ 0 →
          HasSum (fun y : (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1) =>
            Q.sourcePrepared j [] (n+2) (fun l => (α l,y.1 l)) y.2.val *
              (jetSymbolPhase α u y.2.val * jetWordMultiplier α y.1 u)) 0 := by
  obtain ⟨S₁,hS₁,hCompact⟩ :=
    routeBRestoredInitialOrdinaryQuartic_diagonal_withAllUV_on_compact_of_proposition10
      support hsupport hPrinted
  obtain ⟨S₂,hS₂,hLinear⟩ := packet8Density_selectedLinearHistory_of_proposition10 support hsupport hPrinted
  obtain ⟨S₃,hS₃,hSupport⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support 1 hsupport one_pos
  refine ⟨min S₁ (min S₂ S₃),lt_min hS₁ (lt_min hS₂ hS₃),?_⟩
  intro W b s P hs band hBand hPi
  obtain ⟨d₁,hd₁,_,_,_,_,V,hV⟩ := hCompact P (hs.trans (min_le_left ..)) 1 band one_pos hBand hPi
  obtain ⟨r,M,hr,hM,hLin⟩ := hLinear P (hs.trans ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨C,d₂,hd₂,_,hGram,hBulk⟩ :=
    packet8Density_selectedSampledBulkBounds_of_linearHistory P one_pos hr hM.le hLin
  obtain ⟨_,d₃,_,_,hd₃,_,hSuppSeed⟩ := hSupport W s b P
    (hs.trans ((min_le_right ..).trans (min_le_right ..)))
  refine ⟨min d₁ (min d₂ d₃),lt_min hd₁ (lt_min hd₂ hd₃),?_⟩
  intro i g hg A D F hfin c hF Z Q j n α u hu total hRec hNZ
  let hw := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  let V₀ := V ⟨_,hw⟩
  have hAt := hV i hw
  have hEq : F = V₀ := pinnedReferenceOrders_eq D hF hAt.1
  subst F
  obtain ⟨hfin',_,_,_,_,hOrd,_,_,_⟩ :=
    hAt.2 g (hg.trans_le (min_le_left ..)) (-c)
  have hQ : Q = (packet9RouteBReferenceAllOrderRun A band g (-c) V₀ hfin).toPrimitive :=
    congrArg Item5PrescribedExpansion.toPrimitive
      (packet9RouteBReferenceAllOrderRun_negatedContacts A band g c V₀ hfin)
  let J := bulk D (selectedOrdinaryUVEndpoint P i) (g : ℂ)
  have hZero : Q.sourcePrepared j [] = (J j).value := by
    rw [hQ, packet9RouteBReferenceAllOrderRun_prepared_eq_of_length_le_two A band g (-c) V₀ hfin
      j [] (by simp)]
    exact hOrd j
  have hg₂ : ‖(g : ℂ)‖ < d₂ :=
    (Complex.norm_real g).trans_lt (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))
  have hg₃ : ‖(g : ℂ)‖ ≤ d₃ :=
    (Complex.norm_real g).trans_le (hg.le.trans ((min_le_right ..).trans (min_le_right ..)))
  have hB k := hBulk i (g : ℂ) hg₂ k
  have hSeed := (hSuppSeed i (g : ℂ) hg₃).2.2.1
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨_, hSharp⟩ := compactDiagonal_gramReserves hρ hGram
  let q := C.c₁ / C.cΓ
  let x := (1/2)/q
  have hq : 0 < q := div_pos C.c₁_pos C.cΓ_pos
  have hx : 0 ≤ x := div_nonneg (by norm_num) hq.le
  have hSmall : q*x ≤ 1 := by
    dsimp only [x]
    rw [mul_comm, div_mul_cancel₀ _ hq.ne']
    norm_num
  have hNorm (k : ℕ) : (J k).normAt C.κ C.ρ (infraredScale D.shell k) ≤ ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_toReal (hB k).2.2.2.2.1.ne]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ hq).mpr (by rw [mul_comm]; exact (hB k).2.2.2.2.2)
  have hExact := (routeB_bulk_exactMomentumSupport_of_shellBounds D (selectedOrdinaryUVEndpoint P i)
    (g : ℂ) C.κ_pos hρ hx hSmall hSeed (fun k => (hB k).1) hSharp
    (fun k => (hB k).2.2.2.1.1.2) hNorm j).1
  have hCarrier : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u :=
    ⟨fun l => (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ (hu l)).le,hRec⟩
  have hRead : (J j).symbol (n+1) α u = 0 := by
    by_contra h
    exact hNZ (hExact (n+1) α u hCarrier h)
  rw [hZero, ← hRead]
  exact finiteSymbolHasSum (hB j).2.2.2.2.1 C.κ_pos.le hρ
    (div_pos D.shell.dStar.property (by positivity)) n α u

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
