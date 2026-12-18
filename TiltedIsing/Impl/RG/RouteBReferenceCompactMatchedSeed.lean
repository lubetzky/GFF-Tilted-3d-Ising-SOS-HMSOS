-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
public import TiltedIsing.Impl.RG.RouteBReferenceCompactCarry
public import TiltedIsing.Impl.RG.RouteBReferenceMatchedDiagonal
import TiltedIsing.Impl.Reference.W4MarkedPiecesUniform
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVEndpoint
import TiltedIsing.Impl.RG.RouteBReferenceCompactSeedLimit
import TiltedIsing.Impl.RG.RouteBReferenceSelectedOrdinarySeed

/-! # The matched source marginal on the compact Route B family -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem compact_ordinaryOrders_eq_of_viaUV
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    {f : ℕ} (hf : 2 ≤ f) (α : Fin f → Bool × Bool) (r : ℕ)
    (F : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let D := packet7C3SelectedChart P i
    let o : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
    let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
    let width := packet7InitialRadius D / 2
    (∀ E, ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < width * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
        top 0 M r Fin.elim0 α o E) (F E)) →
    selectedOrdinaryUVOrders P i f hf α r = F := by
  intro D o top width hF
  let hq := (selectedNativeUV_positivePlaneMass P 1 one_pos).choose_spec.2
  let hd := hq.choose_spec.2
  let hC := hd.choose_spec.2
  let V := hC.choose_spec.2.choose
  have hSpec := hC.choose_spec.2.choose_spec.1
  let w : Icc (s.val / (4 * (1 + b * s.val))) (1 / 2 : ℝ) :=
    ⟨width, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  obtain ⟨U, C, δ, hC, hδ, hCut, hVol, _⟩ := hSpec f 0 hf Fin.elim0 α
  ext E _
  change V f 0 hf Fin.elim0 α w r E = F E
  have hV := routeB_nativeUVOrder_viaUV_of_compactLimits D Fin.elim0 α o
    (U w) (V f 0 hf Fin.elim0 α w) C δ hC hδ (hCut w)
    (fun n ε hε => (hVol n ε hε).mono fun _ h => h w) top r E
  exact tendsto_nhds_unique hV.2 (hF E).2

/-- The admissible radius and compact UV orders give one restored
shell-zero marginal for both signed contractions, with its one-source UV limits. -/
theorem routeBSelectedOrientedMatchedSeed_withAllUV_on_compactWidths
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (a d bWide : ℝ) (ha : 0 < a) (hd : 0 < d) (hb : 0 < bWide)
    (hbπ : 2 * bWide < Real.pi) :
    ∃ R > 0, ∃ V : K → RouteBReferenceOrders,
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ hw : packet7InitialRadius D / 2 ∈ K,
        let F := V ⟨_, hw⟩
        F.PinnedViaUV D ∧ (
        d ≤ (packet7C3Parameters D).discriminant →
        ∀ (g : ℝ), ‖g‖ < R → ∀ L₀, vacuumRatio D g L₀ →
        ‖nativeStepRatio D g 0‖ ≤ 1/201 →
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
        ∀ (c : Fin 3 → Fin 2 → ℂ), ∃ hfin,
          let X := (routeBRestoreInitialOrdinaryQuartic A g
            (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
          (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
            (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
            ∀ r, F f m hf χ α r = 0) ∧
          (∀ f (hf : 2 ≤ f) χ (α : Fin f → Bool × Bool) r,
            let o : Fin f ⊕ Fin 1 := .inl ⟨0, by omega⟩
            let width := packet7InitialRadius D / 2
            (∀ᵐ x ∂(F f 1 hf χ α r).variation, x o = 0) ∧
              ∀ E, ViaUV D 0 (fun L hL M =>
                let hT := mul_pos (packet7C3PositionScale_pos D) hL
                letI : Fact (0 < width * L) := ⟨hT⟩
                nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
                  ⟨1, by norm_num⟩ 0 M r χ α o E) (F f 1 hf χ α r E)) ∧
          (∀ j, X.sourcePrepared j [] = (bulk D (selectedOrdinaryUVEndpoint P i) g j).value) ∧
          (∀ (e : CoefficientRgEdge) (j : Fin 2),
            X.sourceCarry 0 e j j = c e.2 j) ∧
          ∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧ ∀ e : Fin 3,
            let σ := infraredScale D.shell 0
            let w (χ : Bool) : ℤˣ := if χ then 1 else -1
            let weight (χ : Bool) := -c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
              packet9InitialDensity D g (w χ)
            let I := Bool × MarkedUVPositionIndex 1
            let deg (l : I) := (markedUVPositionLabels D (w l.1)).degree 1 l.2
            let col (l : I) := (markedUVPositionLabels D (w l.1)).colors 1 l.2
            let dirs (l : I) := (markedUVPositionLabels D (w l.1)).directions 1 l.2
            let U (l : I) := (weight l.1 * (nativeDivisor D g 0)⁻¹^(deg l/2)) •
              (markedUVPositionSeed D g (w l.1) 1 l.2).map (fermionRestrict (deg l) 1)
            (Summable fun z : HmsosSampledSourceCoefficient =>
              hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖) ∧
            ∃ J : JetKernel (physicalKernelChart A false).p,
              J.FiniteAt κ ρ σ ∧ J.ReferenceFlavorNeutral ∧
              J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) ∧
              (∀ n α x, HasSum (fun t : Pt =>
                X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] n α x) (J.value n α x)) ∧
              PlaneLeafSymbolInv D deg col dirs U 0 (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J) := by
  obtain ⟨R, hR, V, ⟨η, hη, price, hPrice, γ, hγ, C, _, hMass⟩, hRun⟩ :=
    routeBSelectedOrientedCarry_on_compactWidths P K hK hpos a d ha hd
  obtain ⟨r, hr, hMarked⟩ := markedUVRaw_pieces_normAt_lt_top_uniform P
  refine ⟨min R (min (γ*d) r), lt_min hR (lt_min (mul_pos hγ hd) hr), V, ?_⟩
  intro i A D hw F
  obtain ⟨hNeutral, hUV, hCarry⟩ := hRun i hw
  refine ⟨fun f m hf χ α r => ⟨(hUV f m hf χ α r).1, (hUV f m hf χ α r).2 ⟨1, by norm_num⟩⟩, ?_⟩
  intro hDet g hg L₀ hVac hz hratio c
  have hgR : ‖g‖ < R := hg.trans_le (min_le_left _ _)
  have hgγ : ‖g‖ < γ*d := hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hgr' : ‖g‖ < r := hg.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hgr : (g : ℂ) ∈ ball (0 : ℂ) r :=
    mem_ball_zero_iff.mpr (by simpa only [Complex.norm_real] using hgr')
  have hD := hd.trans_le hDet
  have hscaled : ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hD.le]
    exact (div_le_iff₀ hD).mpr (hgγ.le.trans (mul_le_mul_of_nonneg_left hDet hγ.le))
  obtain ⟨hfin, hCarry⟩ := hCarry hDet g hgR L₀ hVac bWide hb hbπ c
  let ν (f : ℕ) (α : Fin f → Bool × Bool) :=
    if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
      routeBReferenceUVMeasure D g F f 0 hf Fin.elim0 α (hfin f 0 hf Fin.elim0 α)
    else 0
  have hν : ν = selectedOrdinaryUVEndpoint P i g := by
    funext f α
    by_cases hf : 2 ≤ f
    · simp only [ν, dif_pos hf]
      apply routeB_referenceOrdinaryMeasure_eq_selected_of_orders P i g F f hf α
        (fun r => compact_ordinaryOrders_eq_of_viaUV P i hf α (r+1) _
          ((hUV f 0 hf Fin.elim0 α (r+1)).2 ⟨1, by norm_num⟩))
      ext E _
      let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
      let width := packet7InitialRadius D / 2
      have hLimit := ((hUV f 0 hf Fin.elim0 α 0).2 top E).2
      have hz : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 (F f 0 hf Fin.elim0 α 0 E)) := by
        refine hLimit.congr fun L => ?_
        apply Tendsto.limUnder_eq
        refine tendsto_const_nhds.congr fun M => ?_
        dsimp only
        by_cases hL : 0 < L
        · rw [dite_eq_left hL]
          let hT := mul_pos (packet7C3PositionScale_pos D) hL
          letI : Fact (0 < width * L) := ⟨hT⟩
          rw [nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt (by omega)
            (width*L) width hT (packet7C3PositionScale_pos D) top 0 M Fin.elim0 α (.inl ⟨0, by omega⟩),
            zero_apply]
        · rw [dite_eq_right hL]
      exact tendsto_nhds_unique hz tendsto_const_nhds
    · simp only [ν, selectedOrdinaryUVEndpoint, dif_neg hf]
  have hOrd := routeBRestoredInitialOrdinaryQuartic_preparedOrdinary_eq_bulk
    A bWide g c F hfin hratio
  have hOrd' j :
      (routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive.sourcePrepared j [] =
        (bulk D (selectedOrdinaryUVEndpoint P i) g j).value := by
    have h := hOrd j
    change _ = (bulk D (fun _ => ν) g j).value at h
    rw [h]
    unfold bulk
    rw [hν]
  let σ := infraredScale D.shell 0
  have hσ : 0 < σ := div_pos D.shell.dStar.property (by positivity)
  have hPin f hf χ α n := (hUV f 1 hf χ α n).1
  have hDiv : ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 :=
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g 0 hz).trans (by norm_num)
  have hSlice :
      (∑' f : ℕ, ENNReal.ofReal (a^f * price) * ∑' n : ℕ, ENNReal.ofReal (γ^n) *
        (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
          (fun χ α => F f 1 hf χ α n) else 0)) ≤ ENNReal.ofReal C := by
    refine le_trans (ENNReal.tsum_le_tsum ?_) (hMass ⟨_,hw⟩).1
    intro f
    simpa only [pow_one] using (ENNReal.le_tsum (f := fun m : ℕ =>
      ENNReal.ofReal (a^f * price^m) * ∑' n : ℕ, ENNReal.ofReal (γ^n) *
        (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
          (fun χ α => F f m hf χ α n) else 0)) 1)
  obtain ⟨ρ, κ, hρ, hκ, hDisc⟩ :=
    routeBRestoredInitialOrdinaryQuartic_seedDiscMass_of_compactMass A bWide hb hbπ η a price hη ha hPrice
  have hUV₁ f hf χ α r :=
    And.intro (hUV f 1 hf χ α r).1 ((hUV f 1 hf χ α r).2 ⟨1, by norm_num⟩)
  refine ⟨hfin, hNeutral, hUV₁, hOrd', hCarry, κ, ρ, hκ, hρ, fun e => ?_⟩
  have hDisc := hDisc g c F hfin γ hDiv hscaled hPin (ENNReal.ofReal C) ENNReal.ofReal_ne_top hSlice e
  refine ⟨hDisc, routeBRestoredInitialOrdinaryQuartic_matchedSeed_of_discMass_and_viaUV
    A bWide g c F hfin e hb hbπ hκ.le hρ hσ hNeutral hratio hPin ?_
    (fun χ => (hMarked (if χ then 1 else -1) i g hgr).1)
    (fun χ => (hMarked (if χ then 1 else -1) i g hgr).2) hDisc⟩
  intro f hf χ α n E _
  exact (hUV f 1 hf χ α n).2 ⟨1, by norm_num⟩ E

/-- The compact matched seed with its singleton UV limit exposed. -/
theorem routeBSelectedOrientedMatchedSeed_withUV_on_compactWidths
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (a d bWide : ℝ) (ha : 0 < a) (hd : 0 < d) (hb : 0 < bWide)
    (hbπ : 2 * bWide < Real.pi) :
    ∃ R > 0, ∃ V : K → RouteBReferenceOrders,
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ hw : packet7InitialRadius D / 2 ∈ K,
        let F := V ⟨_, hw⟩
        d ≤ (packet7C3Parameters D).discriminant →
        ∀ (g : ℝ), ‖g‖ < R → ∀ L₀, vacuumRatio D g L₀ →
        ‖nativeStepRatio D g 0‖ ≤ 1/201 →
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
        ∀ (c : Fin 3 → Fin 2 → ℂ), ∃ hfin,
          let X := (routeBRestoreInitialOrdinaryQuartic A g
            (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
          (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
            (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
            ∀ r, F f m hf χ α r = 0) ∧
          (∀ f (hf : 2 ≤ f) χ (α : Fin f → Bool × Bool) r,
            let o : Fin f ⊕ Fin 1 := .inl ⟨0, by omega⟩
            let width := packet7InitialRadius D / 2
            (∀ᵐ x ∂(F f 1 hf χ α r).variation, x o = 0) ∧
              ∀ E, ViaUV D 0 (fun L hL M =>
                let hT := mul_pos (packet7C3PositionScale_pos D) hL
                letI : Fact (0 < width * L) := ⟨hT⟩
                nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
                  ⟨1, by norm_num⟩ 0 M r χ α o E) (F f 1 hf χ α r E)) ∧
          (∀ j, X.sourcePrepared j [] = (bulk D (selectedOrdinaryUVEndpoint P i) g j).value) ∧
          (∀ (e : CoefficientRgEdge) (j : Fin 2),
            X.sourceCarry 0 e j j = c e.2 j) ∧
          ∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧ ∀ e : Fin 3,
            let σ := infraredScale D.shell 0
            let w (χ : Bool) : ℤˣ := if χ then 1 else -1
            let weight (χ : Bool) := -c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
              packet9InitialDensity D g (w χ)
            let I := Bool × MarkedUVPositionIndex 1
            let deg (l : I) := (markedUVPositionLabels D (w l.1)).degree 1 l.2
            let col (l : I) := (markedUVPositionLabels D (w l.1)).colors 1 l.2
            let dirs (l : I) := (markedUVPositionLabels D (w l.1)).directions 1 l.2
            let U (l : I) := (weight l.1 * (nativeDivisor D g 0)⁻¹^(deg l/2)) •
              (markedUVPositionSeed D g (w l.1) 1 l.2).map (fermionRestrict (deg l) 1)
            (Summable fun z : HmsosSampledSourceCoefficient =>
              hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖) ∧
            ∃ J : JetKernel (physicalKernelChart A false).p,
              J.FiniteAt κ ρ σ ∧ J.ReferenceFlavorNeutral ∧
              J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) ∧
              (∀ n α x, HasSum (fun t : Pt =>
                X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] n α x) (J.value n α x)) ∧
              PlaneLeafSymbolInv D deg col dirs U 0 (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J := by
  obtain ⟨R, hR, V, hRun⟩ := routeBSelectedOrientedMatchedSeed_withAllUV_on_compactWidths P K hK hpos a d bWide ha hd hb hbπ
  exact ⟨R, hR, V, fun i hw => (hRun i hw).2⟩

/-- The admissible radius and compact UV orders give one restored
shell-zero marginal for both the unary and positive signed contractions. -/
theorem routeBSelectedOrientedMatchedSeed_on_compactWidths
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (a d bWide : ℝ) (ha : 0 < a) (hd : 0 < d) (hb : 0 < bWide)
    (hbπ : 2 * bWide < Real.pi) :
    ∃ R > 0, ∃ V : K → RouteBReferenceOrders,
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ hw : packet7InitialRadius D / 2 ∈ K,
        let F := V ⟨_, hw⟩
        d ≤ (packet7C3Parameters D).discriminant →
        ∀ (g : ℝ), ‖g‖ < R → ∀ L₀, vacuumRatio D g L₀ →
        ‖nativeStepRatio D g 0‖ ≤ 1/201 →
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
        ∀ (c : Fin 3 → Fin 2 → ℂ), ∃ hfin,
          let X := (routeBRestoreInitialOrdinaryQuartic A g
            (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
          (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
            (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
            ∀ r, F f m hf χ α r = 0) ∧
          (∀ j, X.sourcePrepared j [] = (bulk D (selectedOrdinaryUVEndpoint P i) g j).value) ∧
          (∀ (e : CoefficientRgEdge) (j : Fin 2),
            X.sourceCarry 0 e j j = c e.2 j) ∧
          ∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧ ∀ e : Fin 3,
            let σ := infraredScale D.shell 0
            let w (χ : Bool) : ℤˣ := if χ then 1 else -1
            let weight (χ : Bool) := -c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
              packet9InitialDensity D g (w χ)
            let I := Bool × MarkedUVPositionIndex 1
            let deg (l : I) := (markedUVPositionLabels D (w l.1)).degree 1 l.2
            let col (l : I) := (markedUVPositionLabels D (w l.1)).colors 1 l.2
            let dirs (l : I) := (markedUVPositionLabels D (w l.1)).directions 1 l.2
            let U (l : I) := (weight l.1 * (nativeDivisor D g 0)⁻¹^(deg l/2)) •
              (markedUVPositionSeed D g (w l.1) 1 l.2).map (fermionRestrict (deg l) 1)
            (Summable fun z : HmsosSampledSourceCoefficient =>
              hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖) ∧
            ∃ J : JetKernel (physicalKernelChart A false).p,
              J.FiniteAt κ ρ σ ∧ J.ReferenceFlavorNeutral ∧
              J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) ∧
              (∀ n α x, HasSum (fun t : Pt =>
                X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] n α x) (J.value n α x)) ∧
              PlaneLeafSymbolInv D deg col dirs U 0 (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J := by
  obtain ⟨R, hR, V, hRun⟩ :=
    routeBSelectedOrientedMatchedSeed_withUV_on_compactWidths P K hK hpos a d bWide ha hd hb hbπ
  refine ⟨R, hR, V, ?_⟩
  intro i A D hw F hDet g hg L₀ hVac hz hratio c
  obtain ⟨hfin, hNeutral, _, hOrd, hCarry, hMarked⟩ := hRun i hw hDet g hg L₀ hVac hz hratio c
  exact ⟨hfin, hNeutral, hOrd, hCarry, hMarked⟩

end TiltedIsing.Impl.RG.Packet3
