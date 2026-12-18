-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBJointPreparedAllocation
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedLocalizedIncoming
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels
import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
import TiltedIsing.Impl.RG.RouteBReferenceSelectedFourierGuards
import TiltedIsing.Impl.RG.RouteBReferenceSelectedFixedPrice

/-! # Allocation on the selected localized reference state -/

public section

open Classical MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- Assemble the allocation on the plane state supplied by the selected
incoming theorem, using lattice row bounds on the same reference run. -/
theorem packet9RouteB_selectedJointPreparedAllocation_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hContacts :
      ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ}
        {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ band : ℝ, 0 < band → 2*band < Real.pi →
        ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
          let A := movingNativeChart (P.O i.1 i.2)
          let D := packet7C3SelectedChart P i
          ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
          let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
          let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
          ∀ (j n : ℕ) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
              (V : SelectedPlaneWords), Even (n+2) →
            letI : JetSamplingKernel := jetF54SamplingKernel D
            let B := (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
              ((physicalKernelChart A false).input (j := j) (fun i => Q.history i.val)
                (Q.ordinaryPrefix j))
            let R := infraredScale D.shell (j+1)
            let ℓ := (Q.history (j+1)).1
            let L := JetKernel.localize D.shell.p R (B.localReadout R)
            let N := JetKernel.localize D.shell.p R ⟨ℓ.1,ℓ.2.1,0⟩
            let C := JetKernel.localize D.shell.p R ⟨0,0,ℓ.2.2⟩
            let w := ((1 + (Q.history (j+1)).2)⁻¹) ^ ((n+2)/2)
            let μ := planeRetainedMomenta α u
            let γ := planeColourOfLabel D ∘ α
            let p := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
            (∀ l, momentumNorm (D.A (u l)) < 2 * R) →
            (∑ l, infraredPhysicalMomenta D.shell.p α u l) = 0 →
            B.symbol (n+1) α u = p * receiverAction D V Fin.elim0 γ μ →
            (∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧ B.FiniteAt κ ρ R ∧
              (B.trim D.shell (j+1)).FiniteAt κ ρ R) ∧
            w * (N.symbol (n+1) α u - L.symbol (n+1) α u) + C.symbol (n+1) α u =
              p * receiverAction D (selectedP180KineticSubtraction D g (j+1)) Fin.elim0 γ μ) :
    ∃ sMax > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ}
      {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b), s.val ≤ sMax →
      ∀ band : ℝ, 0 < band → 2 * band < Real.pi →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O i.1 i.2)
        ∀ (V : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ),
          V.PinnedViaUV (physicalNativeShellChart A) →
        ∀ (m : ℕ) (ε R : ℝ) (S : ℕ × ℕ → ℝ) (k₀ : ℕ+),
          3 ≤ m + 1 → R / ((k₀ : ℕ) : ℝ) ≤ band →
          ((m + 1 : ℕ) : ℝ) * (R / ((k₀ : ℕ) : ℝ)) < 2 * Real.pi →
          ∃ T : State, Packet9RouteBJointPreparedAllocation A band g c V hfin T m ε R S k₀ := by
  obtain ⟨sI, hsI, hI⟩ :=
    packet9RouteB_selectedLocalizedIncoming_of_proposition10 support hsupport hPrinted hContacts
  obtain ⟨sF, hsF, hFixed⟩ :=
    packet9RouteB_selectedFixedPriceSectors_of_proposition10 support hsupport hPrinted
  obtain ⟨sG, hsG, hGuard⟩ :=
    packet9RouteB_selectedFourierGuards_of_proposition10 support hsupport hPrinted
  refine ⟨min sI (min sF sG), lt_min hsI (lt_min hsF hsG), ?_⟩
  intro W b s P hs band hband hpi
  obtain ⟨_, _, _, _, _, _, _, _, dI, hdI, hIncoming⟩ :=
    hI P (hs.trans (min_le_left ..)) band hband hpi 1 1 one_pos
  obtain ⟨_, _, _, _, _, _, dF, _, _, _, _, _, hdF, _, _, hReserve⟩ :=
    hFixed P (hs.trans ((min_le_right ..).trans (min_le_left ..))) band hband hpi
  obtain ⟨dG, hdG, hGuards⟩ :=
    hGuard P (hs.trans ((min_le_right ..).trans (min_le_right ..))) band hband hpi
  refine ⟨min dI (min dF dG), lt_min hdI (lt_min hdF hdG), ?_⟩
  intro i g hg A V hfin c hPinned m ε R S k₀ hm hBand hSmall
  let D := physicalNativeShellChart A
  obtain ⟨hDensity, hSelected⟩ := hIncoming i g (hg.trans_le (min_le_left ..))
  obtain ⟨T, _, hSeed, hState⟩ := hSelected V hfin c hPinned (m+1)
  have hMass := hReserve i g (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))
    V hfin c hPinned
  have hLine := (hGuards i g (hg.trans_le ((min_le_right ..).trans (min_le_right ..)))
    V hfin c hPinned).2
  have hz (j : ℕ) : ‖nativeStepRatio D g j‖ ≤ 1 / 2 := (hState j).2.1
  have hRatio (j : ℕ) : 1 + routeBReferenceIncoming D g j ≠ 0 := by
    cases j with
    | zero => simp [routeBReferenceIncoming]
    | succ j =>
      intro h
      have hNeg : nativeStepRatio D g (j+1) = -1 := by
        simp only [routeBReferenceIncoming] at h
        linear_combination h
      have hBound := hz (j+1)
      rw [hNeg] at hBound
      norm_num at hBound
  refine ⟨T, ⟨hm, hBand, hSmall⟩, hPinned, hband, hpi, hDensity, ?_, ?_⟩
  · intro f n hf he _ β col
    rw [hSeed]
    exact packet9RouteBReferencePlaneSeed_apply D g c V hfin hf he β col
  intro j B U ok
  rcases hState j with ⟨hFourier, _, _, _, hHist, _, hTest, Wout, hWords, hReceiver⟩
  let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c V hfin
  let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
  change Packet9RouteBPreparedIncomingOnBand D j band (m+1) (Q.sourcePrepared j) U at hFourier
  have hSector (f n : ℕ) (hf : 2 ≤ f) (he : Even f) (hn : n ≤ m+1) (β) (col) :=
    hWords f n hf he hn β col
  refine ⟨hz j, ⟨Wout, ?_, hReceiver⟩, ?_, ?_⟩
  · intro f n hf he hn β col
    rcases hSector f n hf he hn β col with ⟨hB, hU, hInt, _, hSum, hNext, _, hNeutral⟩
    exact ⟨hB, hU, hInt, hSum, hNext, hNeutral⟩
  · intro n hn col f hf he χ τ α hCharge p η hp hη z hRecip
    have hLeg (δ : JetMultiIndex) (l : Fin f) :
        routeBVacuumJetLegEquiv D (α l, δ) = ((χ l, τ l), δ) := by
      have h := (routeBVacuumJetLegEquiv D).apply_symm_apply ((χ l, τ l), JetMultiIndex.zero)
      exact congrArg (fun a : SelectedPlaneLeg => (a.1, δ)) h
    have hAngular (l : Fin n) :
        referenceWickAngularMomentum ((referenceWickCenterMomentum ∘ η) l) = η l :=
      referenceWickAngularMomentum_center (η l)
    have h := hFourier f n hf he hn α p (referenceWickCenterMomentum ∘ η) col hCharge hp
      (fun l => by rw [hAngular]; exact hη l)
    simp only [Function.comp_apply, referenceWickAngularMomentum_center, hLeg] at h
    exact h hRecip
  · intro a ha k hk
    have hkReal : ((k₀ : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hk
    have hRadius : R / ((k : ℕ) : ℝ) ≤ R / ((k₀ : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (ha.1.le.trans ha.2.1.le) (by positivity) hkReal
    have hBandK := hRadius.trans hBand
    have hSmallK := (mul_le_mul_of_nonneg_left hRadius (by positivity : 0 ≤ ((m+1 : ℕ) : ℝ))).trans_lt hSmall
    have hTestAt := hTest m rfl a k
    obtain ⟨hInt, hPlaneSum⟩ := hTestAt
    obtain ⟨hWordSum, hTestSum⟩ := (hMass j).2.2.2.2 m
    have hOK (col : Fin (m+1) → Fin 3)
        (d : SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
        ok U d col :=
      hHist _ col d le_rfl ⟨.inr 0⟩
    refine ⟨fun u => ⟨hOK u.1 u.2, complexMeasure_isFiniteMeasure_variation _, hInt u⟩,
      hPlaneSum, hWordSum, hTestSum a k, ?_⟩
    rintro ⟨r, d, owner⟩
    exact packet9RouteB_signedAllocation_eq_of_incoming A band g c V hfin
      (RouteBReferenceOrders.neutral_of_pinnedViaUV hPinned) hRatio j (hz j) d owner ha k
      hBandK hSmallK U (hLine j)
      (fun f n hf he hn β col => (hSector f n hf he hn β col).2.2.2.2.2.2.2)
      (fun f n hf he hn β col => (hSector f n hf he hn β col).2.1)
      ⟨fun _ _ => complexMeasure_isFiniteMeasure_variation _, fun d col => hOK col d⟩
      hWordSum (hTestSum a k) hFourier

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
