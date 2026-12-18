-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeSelectedSymbols
public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinarySymbolPrefix
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryTrackGrouping
import TiltedIsing.Impl.RG.DensitySampledHistoryDisc
import TiltedIsing.Impl.RG.DensitySampledSelectedBounds
import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer

/-! # The selected derivative track with incoming symbols and contact limits -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The pinned derivative seed gives both the ordinary contact limits and the
conserved sampled symbols of its actual iterates. The plane and sampled
weights and the coupling disc are fixed before choosing the chart. -/
theorem packet9RouteB_selectedDerivativeContactTrack_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (band cap G : ℝ), 0 < band → 2*band < Real.pi → 0 < cap →
      ∃ κ > 0, κ ≤ cap ∧ ∃ ρ ≥ (1 : ℝ), 20 * Real.sqrt G ≤ ρ ∧
      ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let base := packet9RouteBDerivativeSeedBase
        let D := packet7C3SelectedChart P i
        let bulkAt := bulk D (selectedOrdinaryUVEndpoint P i) g
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        ∃ v : NativePositionWords base.2,
          let Y := nativePositionPlaneTrack base D g 1 0 v
          let L j := (nativePositionTrackLabels base j).2
          let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
          (∀ l : NativePositionLocalLabel 0,
            v 0 (.inr l) = VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)) ∧
          (∀ f (hf : 2 ≤ f) (he : Even f) (β : Fin f → Bool × Bool) (E : Set (Pos f 0)),
            HasSum (fun r : ℕ => v 0 (.inl ⟨⟨f,hf,he⟩,r,β⟩) E)
              (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin) f 0
                (fun l => (β l, JetMultiIndex.zero)) Fin.elim0 E)) ∧
          ∀ j,
            nativeJetPlaneFamilyMass ((L j).degree 0) κ ρ (R j) (R j)
              ((L j).directions 0) (Y j 0) ≤ ENNReal.ofReal (B * ‖g‖) ∧
            (∀ l, PlaneFlavourNeutral D ((L j).colors 0 l) ∨ Y j 0 l = 0) ∧
            (∀ lab : NativePositionLocalLabel 0,
              nativePositionShellTaylorContacts (L j) (nativePositionShellGeometryP D g j)
                nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j) 0 lab -
                  nativePositionKineticContacts D g (j+1) 0 lab =
                    nativePositionPrescribedContacts D g 1 (j+1) 0 lab) ∧
            PlaneLeafSymbolInv D ((L j).degree 0) ((L j).colors 0)
              ((L j).directions 0) (Y j 0) j (fun f => (packet7C3SeedPhysicalFactor D f : ℂ))
              (bulkAt j) ∧
            (bulkAt j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) ∧
            let dirs := nativePositionTrackLabels_directions_length_le_two base
              packet9RouteB_derivativeSeedBase_directions_le_two j 0
            let tag (t : (nativePositionTrackLabels base j).1 0) : SectorWord 0 :=
              let q := nativePositionGroupedWordIndex (L j) dirs t
              ⟨q.1.val,q.2,Fin.elim0⟩
            ∃ U : SelectedPlaneWords,
              (∀ q E, MeasurableSet E → HasSum (fun t : tag ⁻¹' {q} =>
                (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) t.property) (Y j 0 t.val)) E)
                (U q.1 0 q.2.1 q.2.2 E)) ∧
              (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
                boundedSourceInputActivity 0 κ ρ 1 j U ⟨f,0,p⟩) ≤ ENNReal.ofReal (B*‖g‖) := by
  obtain ⟨S₀,hS₀,HSeed⟩ := packet9RouteB_selectedDerivativeSeedSymbol_of_finiteAt
    support hsupport hPrinted
  obtain ⟨S₁,hS₁,HLinear⟩ := packet8Density_selectedLinearHistory_of_proposition10
    support hsupport hPrinted
  obtain ⟨S₂,hS₂,HExact⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support 1 hsupport one_pos
  refine ⟨min S₀ (min S₁ S₂),lt_min hS₀ (lt_min hS₁ hS₂),?_⟩
  intro W b s P hs band cap G hband hπ hcap
  obtain ⟨θ,Γ,κ₀,a,hθ,hΓ,hκ₀,ha,H⟩ :=
    packet9RouteB_derivativeOrdinarySymbols_of_seed_and_compactBounds P
  let K := max (a + 4 * Real.sqrt Γ) (2*a)
  have hK : 0 < K := (mul_pos two_pos ha).trans_le (le_max_right ..)
  obtain ⟨κ,hκ,hκcap,ρ,hρ,hG,d,B,hd,hB,HTrack⟩ :=
    HSeed P (hs.trans (min_le_left ..)) band (min cap κ₀) (max G (K^2))
      hband hπ (lt_min hcap hκ₀)
  have hKρ : K ≤ ρ := by
    have h := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (le_max_right G (K^2))) (by norm_num : (0 : ℝ) ≤ 20)).trans hG
    rw [Real.sqrt_sq hK.le] at h
    linarith
  have hReserve : a + 4 * Real.sqrt Γ ≤ ρ := (le_max_left ..).trans hKρ
  have hCarry : a + ρ/4 ≤ ρ := by
    have h : 2*a ≤ ρ := (le_max_right ..).trans hKρ
    linarith
  have hGramPlane : Γ ≤ (ρ/4)^2 := by
    have h : Real.sqrt Γ ≤ ρ/4 := by linarith
    calc
      Γ = (Real.sqrt Γ)^2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ (ρ/4)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h _
  obtain ⟨r,M,hr,hM,hHistory⟩ := HLinear P
    (hs.trans ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨C,dC,hdC,_,hGram,hBounds⟩ :=
    packet8Density_selectedSampledBulkBounds_of_linearHistory P one_pos hr hM.le hHistory
  obtain ⟨_,dE,_,_,hdE,_,hExact⟩ := HExact W s b P
    (hs.trans ((min_le_right ..).trans (min_le_right ..)))
  let δ := min (min d dC) (min dE ((1/2)/(θ*B)))
  have hθB : 0 < θ*B := mul_pos hθ hB
  have hδ : 0 < δ := lt_min (lt_min hd hdC)
    (lt_min hdE (div_pos (by norm_num) hθB))
  refine ⟨κ,hκ,hκcap.trans (min_le_left ..),ρ,hρ,?_,δ,B,hδ,hB,?_⟩
  · exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left G (K^2)))
      (by norm_num)).trans hG
  intro i g hg base D bulkAt F hfin c hPin
  have hLimits : ‖g‖ < min d dC ∧ ‖g‖ < min dE ((1/2)/(θ*B)) := lt_min_iff.mp hg
  obtain ⟨hgD,hgC⟩ := lt_min_iff.mp hLimits.1
  obtain ⟨hgE,hgSmall⟩ := lt_min_iff.mp hLimits.2
  have hgC' : ‖(g : ℂ)‖ < dC := by simpa only [Complex.norm_real] using hgC
  have hgE' : ‖(g : ℂ)‖ ≤ dE := by simpa only [Complex.norm_real] using hgE.le
  have hAt := hBounds i (g : ℂ) hgC'
  have hRatio (k : ℕ) : 1 + routeBReferenceIncoming D g k ≠ 0 := by
    cases k with
    | zero => simp [routeBReferenceIncoming]
    | succ k => exact (hAt (k+1)).2.1
  obtain ⟨v,hAtoms,hBare,hZero,hRun⟩ := HTrack i g hgD F hfin c hPin
    C.κ_pos.le (zero_lt_one.trans_le C.rho_ge_one) hRatio (hAt 0).2.2.2.2.1
  have hSmall : θ * (B * ‖g‖) ≤ (1/2 : ℝ) := by
    have h := (lt_div_iff₀ hθB).mp hgSmall
    rw [mul_comm ‖g‖, mul_assoc] at h
    exact h.le
  have hSmall' : ENNReal.ofReal θ * ENNReal.ofReal (B * ‖g‖) ≤ 1/2 := by
    rw [← ENNReal.ofReal_mul hθ.le]
    calc
      _ ≤ ENNReal.ofReal (1/2 : ℝ) := ENNReal.ofReal_le_ofReal hSmall
      _ = _ := by norm_num [ENNReal.ofReal_div_of_pos]
  have hInput := (hExact i (g : ℂ) hgE').2.2.1
  have hInv := H i (g : ℂ) v C hκ (hκcap.trans (min_le_right ..)) hReserve hCarry hGramPlane hGram
    (fun j => ⟨(hAt j).1,(hAt j).2.2.2.1,(hAt j).2.2.2.2⟩) hInput
    (fun j => ⟨(hRun j).1.trans_lt ENNReal.ofReal_lt_top,
      (mul_le_mul' le_rfl (hRun j).1).trans hSmall'⟩)
    (fun j => (hRun j).2.1) hZero
  refine ⟨v,hAtoms,hBare,fun j =>
    ⟨(hRun j).1,(hRun j).2.1,(hRun j).2.2,(hInv j).1,(hInv j).2.1,?_⟩⟩
  intro dirs tag
  let : Countable ((nativePositionTrackLabels base j).1 0) :=
    packet9RouteB_derivativeTrackLabels_countable j 0
  obtain ⟨U,hSet,hMass⟩ := packet9RouteB_groupedOrdinaryTrack_of_planeMass
    (nativePositionTrackLabels base j).2 dirs (nativePositionPlaneTrack base D g 1 0 v j)
    κ ρ j 0 hκ.le (zero_lt_one.trans_le hρ) ((hRun j).1.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨U,hSet,hMass.trans (hRun j).1⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
