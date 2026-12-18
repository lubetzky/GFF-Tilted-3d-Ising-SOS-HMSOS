-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedDiagonalZero
public import TiltedIsing.Impl.RG.RouteBReferenceCompactSampledSeed
import TiltedIsing.Impl.RG.RouteBReferenceSelectedNativeGuards
import TiltedIsing.Impl.RG.RouteBReferenceNativeOppositeLimit
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.RouteBReferenceSingletonDiscPropagation
import TiltedIsing.Impl.RG.DensityReferenceVolume
import TiltedIsing.Impl.RG.DensitySampledHistoryDisc
import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral
import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer
import TiltedIsing.Impl.Reference.W4FirstShellAnalyticData
import TiltedIsing.Impl.RG.JetKernelSharpReserve

/-! # The shell-zero diagonal on the compact Route B selection -/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

private theorem compactDiagonal_gramReserves {cΓ ρ : ℝ}
    (hρ : 0 < ρ) (hGram : 50 * Real.sqrt cΓ ≤ ρ) :
    (Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) ∧
    ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
  have hGram' : Real.sqrt cΓ / ρ ≤ 1 / 50 :=
    (div_le_iff₀ hρ).mpr (by linarith)
  have hRoot : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨by linarith, fun ζ hζ => by linarith [jetSharp_normalization_reserve ζ hζ]⟩

/-- The compact reference orders at the admissible source radius carry
the shell-zero diagonal identity and the sampled singleton disc masses
at every prepared depth. -/
theorem routeBRestoredInitialOrdinaryQuartic_diagonal_zero_on_compact_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ bWide : ℝ, 0 < bWide → 2 * bWide < Real.pi →
      let K := Icc (s.val / (4 * (1 + b*s.val))) (1/2)
      ∃ δ > 0, ∃ C : JetFlowConstants, ∃ V : K → RouteBReferenceOrders,
        ∀ (i : W.weights × DressedSourceParameter s.val b),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ hw : packet7InitialRadius D / 2 ∈ K, let F := V ⟨_, hw⟩
        ∀ (g : ℝ), ‖g‖ < δ → ∀ (c : Fin 3 → Fin 2 → ℂ), ∃ hfin,
        let X := (routeBRestoreInitialOrdinaryQuartic A g
          (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
        (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
          (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
          ∀ n, F f m hf χ α n = 0) ∧
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) ∧
        (∀ j, X.sourcePrepared j [] = (bulk D (selectedOrdinaryUVEndpoint P i) g j).value) ∧
        (∀ (e : Fin 3) (j : ℕ),
          Summable fun z : HmsosSampledSourceCoefficient =>
            hmsosSampledSourceDiscWeight C.κ C.ρ (infraredScale D.shell j) 0 z *
              ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) ∧
        ∀ e t, X.bilinearRead 0 e t t =
          c e.2 t * (nativeDivisor D g 1 *
            packet7C3Density D g 1 (packet7C3Chirality (referenceLatticeOrientedFlavor D t))) := by
  obtain ⟨S₀, hS₀, hLinear⟩ := packet8Density_selectedLinearHistory_of_proposition10 support hsupport hPrinted
  obtain ⟨S₁, hS₁, hNative⟩ := routeB_selectedNativeGuards_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hDensity⟩ := selectedNativeFiniteDensity_tendsto_allChiralities_of_proposition10
    support hsupport hPrinted
  obtain ⟨S₃, hS₃, hOpposite⟩ := routeB_selectedNativeOppositeProbe_tendsto_zero_of_proposition10
    support hsupport hPrinted
  obtain ⟨S₄, hS₄, hDiag⟩ := routeBRestoredInitialOrdinaryQuartic_diagonal_zero_of_matchedMarginal support hsupport
  obtain ⟨S₅, hS₅, hSupport⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support 1 hsupport one_pos
  obtain ⟨cap, hcap, hPropagation⟩ := routeBRestoredInitialOrdinaryQuartic_singletonDiscMass_of_seed_and_bulkBounds
  refine ⟨min (min S₀ S₁) (min (min S₂ S₃) (min S₄ (min S₅ 1))),
    lt_min (lt_min hS₀ hS₁) (lt_min (lt_min hS₂ hS₃) (lt_min hS₄ (lt_min hS₅ one_pos))), ?_⟩
  intro W b s P hs bWide hb hbπ K
  simp only [le_min_iff] at hs
  obtain ⟨r, M, hr, hM, hLin⟩ := hLinear P hs.1.1
  obtain ⟨d₁, hd₁, hRun⟩ := hNative P hs.1.2
  obtain ⟨d₂, hd₂, hDen⟩ := hDensity P hs.2.1.1
  obtain ⟨d₃, hd₃, hOpp⟩ := hOpposite P hs.2.1.2
  obtain ⟨d₄, hd₄, hZero⟩ := hDiag P hs.2.2.1
  obtain ⟨_, d₅, _, _, hd₅, _, hSuppSeed⟩ := hSupport W s b P hs.2.2.2.1
  let widthFloor := s.val / (4 * (1 + b*s.val))
  have hw : 0 < widthFloor := by dsimp only [widthFloor]; positivity [P.hb, s.property]
  have hpos : K ⊆ Ioi 0 := fun _ hx => hw.trans_le hx.1
  obtain ⟨d₀, hd₀, C, V, hκCap, hGram, hSeed⟩ :=
    routeBSelectedOrientedMatchedSeed_at_sampledPrice_of_linearHistory P K isCompact_Icc hpos
      widthFloor bWide cap hw hb hbπ hcap (fun _ hw' => hw'.1) hr hM.le hLin
  refine ⟨min (min d₀ d₁) (min (min d₂ d₃) (min d₄ d₅)),
    lt_min (lt_min hd₀ hd₁) (lt_min (lt_min hd₂ hd₃) (lt_min hd₄ hd₅)), C, V, ?_⟩
  intro i A D hw' F g hg c
  simp only [lt_min_iff] at hg
  obtain ⟨⟨L₀, hVac⟩, hRatio, hq, hGuards⟩ := hRun i g hg.1.2
  obtain ⟨hfin, hNeutral, hOrd, hCarry, hBounds, hMarginal⟩ :=
    hSeed i hw' g hg.1.1 L₀ hVac hRatio c
  let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
  let B := bulk D (selectedOrdinaryUVEndpoint P i) g
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hCov := routeBRestoredInitialOrdinaryQuartic_prepared_covariant_of_orderSupport
    A bWide g c F hfin hNeutral hRatio
  have hLaw := routeBRestoredInitialOrdinaryQuartic_sourcePrepared_singleton_law A bWide g c F hfin
  refine ⟨hfin, hNeutral, hRatio, hOrd, ?_, ?_⟩
  · intro e
    refine hPropagation A bWide g c F hfin C.κ_pos hκCap hρ hGram hRatio B
      (fun j => ⟨(hBounds j).2.2.2.1, hOrd j, (hBounds (j+1)).2.2.1, (hBounds j).2.2.2.2⟩) e
      (hMarginal e).1
  · intro e t
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
    have hDen' := hDen i (g : ℂ) (mem_ball_zero_iff.mpr (by simpa only [Complex.norm_real] using hg.2.1.1)) w
    have hOpp' := hOpp i (-w) (g : ℂ) (mem_ball_zero_iff.mpr (by simpa only [Complex.norm_real] using hg.2.1.2))
    obtain ⟨hDisc, J, hJ, hJNeu, hJSupp, hRead, hInv⟩ := hMarginal e.2
    obtain ⟨hz, _, _, hShell, hB, hSmall⟩ := hBounds 0
    obtain ⟨hReserve, hSharp⟩ := compactDiagonal_gramReserves hρ hGram
    have hS := (hSuppSeed i (g : ℂ) (by simpa only [Complex.norm_real] using hg.2.2.2.le)).2.2.1
    have hSupp := bulk_exactMomentumSupport_zero_of_shellBounds D (selectedOrdinaryUVEndpoint P i)
      (g : ℂ) C.κ_pos hρ ENNReal.toReal_nonneg (hSmall.trans (by norm_num)) hS (hz.trans_lt (by norm_num))
      hSharp hShell.1.2 (by rw [ENNReal.ofReal_toReal hB.ne])
    have hPair : X.paired 0 = sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true 0) :=
      (routeBOrientedTaylorRun_paired_eq_nativeShell A bWide g c F hfin 0 (hRatio 0)).1
    obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl (X.paired 0) C.κ (infraredScale D.shell 0) C.c₁ C.cΓ) :=
      hPair.symm ▸ hShell.1.2
    have hσ : infraredScale D.shell 0 ≤ 1 := by
      rw [packet7W4_selectedChart_infraredScale_zero P i]
      linarith only [hs.2.2.2.2]
    exact hZero i g hg.2.2.1 bWide c F hfin e t hz (hRatio 0) (hBounds 1).2.1 (hq w)
      (hCarry (0,e.2) t) (fun j => hDen' j.val)
      (fun j => by simpa only [neg_neg] using hOpp' j.val)
      ((hGuards 0).2.mono fun _ h => ⟨h.1, h.2.2⟩) (hCov 0) (hLaw 0) G J
      C.κ_pos hρ hσ hReserve (hOrd 0) hB hSmall hDisc hJ hJSupp hSupp hJNeu
      (bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i (g : ℂ) 0) hRead hInv

end TiltedIsing.Impl.RG.Packet3
