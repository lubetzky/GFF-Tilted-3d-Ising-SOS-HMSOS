-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredOrdinaryFlow
public import TiltedIsing.Impl.RG.RouteBReferenceOrientedNeutral
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalCanonicalOrders
import TiltedIsing.Impl.RG.RouteBReferenceMixedSampleMass
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTranslation
import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import TiltedIsing.Impl.RG.JetKernelRelativeMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredDatum
import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
import TiltedIsing.Impl.RG.DensitySampledUnitRootMass
import TiltedIsing.Impl.RG.DensitySampledUnitSlotMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingCharge
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral
import TiltedIsing.Impl.Reference.C3SeedFlavorNeutral
import all TiltedIsing.Impl.RG.RouteBReferencePrefixNeutral
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import Mathlib.Tactic

/-! # The singleton consumer on the restored Route B prefix -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Every prepared word of the restored run conserves each flavor. The
empty word uses the C.3 bulk flow, while the sourced words retain the
ordered contraction and diagonal local restore. -/
theorem routeBRestoredInitialOrdinaryQuartic_prepared_neutral_of_orderSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (k : ℕ) (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive.sourcePrepared k w n a x = 0 := by
  let B := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
  let D := physicalKernelChart A false
  let G := physicalNativeShellChart A
  let ν (f : ℕ) (α : Fin f → Bool × Bool) :=
    if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor G f : ℂ) •
      routeBReferenceUVMeasure G g V f 0 hf Fin.elim0 α (hfin f 0 hf Fin.elim0 α)
    else 0
  have hν (f : ℕ) (α : Fin f → Bool × Bool) (ω : Bool)
      (hα : (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0) :
      ν f α = 0 := by
    dsimp only [ν]
    split_ifs with hf
    · unfold routeBReferenceUVMeasure
      rw [referenceUV_sumCoefficients_eq_zero _ _
        (fun r => by rw [hV f 0 hf Fin.elim0 α ω hα r, smul_zero]), smul_zero]
    · rfl
  letI : JetSamplingKernel := jetF54SamplingKernel G
  have hSeed : (packet7C3SampledOrdinarySeed G ν
      (1 + packet7C3SelectedNativeRatios G g 0)).ReferenceFlavorNeutral := by
    rw [packet7C3SampledOrdinarySeed_eq_trim_pretrimEndpoint]
    apply JetKernel.ReferenceFlavorNeutral.trim
    intro n a x h
    change _ * (o4PretrimEndpoint G (packet7C3OrdinaryPhysicalCoefficients G ν)).value n a x = 0
    rw [packet7C3PretrimEndpoint_referenceFlavorNeutral_of_chiralitySupport G ν hν n a x h, mul_zero]
  have hOrd (j n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
      (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) : B.sourcePrepared j [] n a x = 0 := by
    rw [routeBRestoredInitialOrdinaryQuartic_preparedOrdinary_eq_bulk A b g c V hfin hratio j]
    exact sourceRGFlowInput_referenceFlavorNeutral G _ _ _ hSeed j n a x ha
  have hPair (j : ℕ) (l m) (hm : (B.paired j).value l m ≠ 0) :
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
    change ((routeBOrientedTaylorRun A b g c V hfin).toPrimitive.paired j).value l m ≠ 0 at hm
    rw [(routeBOrientedTaylorRun_paired_eq_nativeShell A b g c V hfin j (hratio j)).1] at hm
    exact sourceRGShellPairing_referenceFlavorCharge G _ _ _ hm
  induction k generalizing w n with
  | zero =>
    cases w with
    | nil => exact hOrd 0 n a x ha
    | cons e es =>
      exact routeBOrientedTaylorRun_prepared_neutral_of_orderSupport
        A b g c V hfin hV hratio 0 (e :: es) n a x ha
  | succ k ih =>
    change B.sourcePrepared (k+1) w n a x = 0
    cases w with
    | nil => exact hOrd (k+1) n a x ha
    | cons e es =>
      have hU : ∀ w n (a : Fin n → JetLeg) x,
          (∑ i, referenceFlavorCharge (a i).1) ≠ 0 →
          orderedField (B.paired k) (B.sourcePrepared k) w n a x = 0 :=
        orderedField_flavorVanishing _ (hPair k) _ (fun w n a x h => ih w n a x h)
      have hp : B.sourcePrefix (k+1) (e,es) n a x = 0 := by
        change (if es = [] then D.sourceR (k+1) e
          (orderedField (B.paired k) (B.sourcePrepared k) (e :: es))
          else orderedField (B.paired k) (B.sourcePrepared k) (e :: es)) n a x = 0
        split_ifs
        · exact sourceR_flavorVanishing _ _ _ _ (hU (e :: es)) n a x ha
        · exact hU (e :: es) n a x ha
      have hl : sourceLocal e (B.source (k+1) e) n a x = 0 := by
        refine sourceLocal_diagonal_flavorVanishing e _ ?_ n a x ha
        intro u v huv
        change (if u = v then _ else (0 : ℂ)) = 0
        rw [ite_eq_right huv]
      simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
        sourceRGRawAdd, sourceRGRawNormalize, hp, mul_zero, zero_add]
      split_ifs
      · exact hl
      · rfl

/-- The ordered shell integration of the oriented input gives zero readout
between distinct flavors, including on the first receiving shell. -/
theorem routeBRestoredInitialOrdinaryQuartic_bilinearRead_offDiagonal
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2) (hij : i ≠ j) :
    (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive.bilinearRead
      k e i j = 0 := by
  let G := physicalNativeShellChart A
  let B := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
  have hG (l m) (h : (B.paired k).value l m ≠ 0) :
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
    change ((packet8RouteBReferencePhaseZeroRun A b g c V hfin).toPrimitive.paired k).value l m ≠ 0 at h
    rw [packet8RouteBReferencePhaseZeroRun_paired A b g c V hfin k,
      packet8RouteBReferenceRun_paired A g c V hfin k (hratio k)] at h
    exact sourceRGShellPairing_referenceFlavorCharge G _ l m h
  have hu := routeBRestoredInitialOrdinaryQuartic_prepared_neutral_of_orderSupport
    A b g c V hfin hV hratio k
  have ha : (∑ l, referenceFlavorCharge (![jetBlackLabel i, jetWhiteLabel j] l)) ≠ 0 := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hW (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
      bilinear e (orderedField (B.paired k) (B.sourcePrepared k) [e])
        ![jetBlackLabel i, jetWhiteLabel j] m x = 0 :=
    orderedField_flavorVanishing _ hG _ hu [e] 2 _ _ ha
  change sourceBilinearSymbol ![jetBlackLabel i, jetWhiteLabel j]
    (bilinear e (orderedField (B.paired k) (B.sourcePrepared k) [e])
      ![jetBlackLabel i, jetWhiteLabel j]) 0 = 0
  simp only [sourceBilinearSymbol, hW, zero_mul, tsum_zero, Finset.sum_const_zero]

/-- The diagonal read at any edge is its read at the origin with the same
orientation. The common translation acts trivially on this neutral probe. -/
theorem Item5PrimitivePrefix.bilinearRead_diagonal_eq_origin_of_covariant
    {D : KernelChart} (X : Item5PrimitivePrefix D) (k : ℕ)
    (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared k))
    (e : CoefficientRgEdge) (i : Fin 2) :
    X.bilinearRead k e i i = X.bilinearRead k (0,e.2) i i := by
  let t := selectedPatchFourierCoord e.1
  have he : physicalT2ShiftEdge t (0,e.2) = e := by
    simp [physicalT2ShiftEdge, t, selectedPatchFourierCoord]
  let a : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
  have hm : jetWordMomentum D.p (fun l => (a l, JetMultiIndex.zero)) = 0 := by
    apply jetWordMomentum_eq_zero_of_referenceFlavorNeutral
    fin_cases i <;> decide
  have h := physicalT2_symbol_translate (e := (0,e.2))
    ((hCov.orderedField (X.paired k)) t [(0,e.2)]) a
  have hphase : renormalizedLatticeCharacter 0 t = 1 := by
    simp [renormalizedLatticeCharacter, sourceMomentumDot]
  simp only [List.map_cons, List.map_nil, he, hm, hphase, mul_one] at h
  exact h

/-- An equality on the single diagonal probe supplies the prescribed
local restore at the next depth. Separate flavor support handles the
other entries of the same bilinear. -/
theorem routeBRestoredInitialOrdinaryQuartic_singleton_local_of_diagonalRead
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2) :
    let D := physicalNativeShellChart A
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    (i = j → X.toPrimitive.bilinearRead k e i j =
      c e.2 i * (nativeDivisor D g (k+1) * packet7C3Density D g (k+1) w)) →
    X.source (k+1) e i j = (1 + (X.history (k+1)).2)⁻¹ * X.toPrimitive.bilinearRead k e i j := by
  intro D X w hDiag
  change (if i = j then c e.2 i * packet7C3Density D g (k+1) w else 0) =
    (nativeDivisor D g (k+1))⁻¹ * X.toPrimitive.bilinearRead k e i j
  by_cases h : i = j
  · have hz : nativeDivisor D g (k+1) ≠ 0 := hratio (k+1)
    rw [if_pos h, hDiag h, mul_left_comm, inv_mul_cancel_left₀ hz]
  · rw [if_neg h, routeBRestoredInitialOrdinaryQuartic_bilinearRead_offDiagonal
      A b g c V hfin hV hratio k e i j h, mul_zero]

/-- The incoming disc bounds justify the complete sampled diagonal order sum.
The proper unary value and the positive values use the same marked marginal,
with the incoming carry added only at order zero. -/
theorem Item5PrimitivePrefix.diagonalOrdinaryOrders_hasSum_canonical_of_discMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (k : ℕ) (e : Fin 3)
    (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared k))
    (hLaw : SourceLaw (fun u => X.sourcePrepared k [u.1]))
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired k) κ s c₁ cΓ)
    (hs : s ≤ 1) (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel D.p) (hOrd : X.sourcePrepared k [] = V.value) (hV : V.FiniteAt κ ρ s)
    (hSmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared k [(0,e)] z.1 z.2.1 z.2.2‖)
    (hz : (X.history 0).2 = 0) :
    ∃ J : JetKernel D.p, J.FiniteAt κ ρ s ∧
      (∀ n a x, HasSum (fun t : Pt => X.sourcePrepared k [(selectedPatchFourierCoord t,e)] n a x)
        (J.value n a x)) ∧
      ∀ i : Fin 2,
        let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
        HasSum (X.diagonalOrdinaryOrder k (0,e) i) (X.bilinearRead k (0,e) i i) ∧
        X.diagonalOrdinaryOrder k (0,e) i 0 = X.sourceCarry k (0,e) i i +
          TiltedIsing.Impl.Reference.Packet7R1.wickFibreValue (X.paired k)
            (TiltedIsing.Impl.Reference.Packet7R1.markedKernel J V) α 0 0 ∧
        ∀ r : ℕ, X.diagonalOrdinaryOrder k (0,e) i (r+1) = ((r+1).factorial : ℂ)⁻¹ *
          TiltedIsing.Impl.Reference.Packet7R1.wickFibreValue (X.paired k)
            (TiltedIsing.Impl.Reference.Packet7R1.markedKernel J V) α 0 (r+1) := by
  classical
  obtain ⟨J, hJ, hRead, hCanonical⟩ :=
    X.diagonalOrdinaryOrders_eq_canonical_of_originDiscMass k e hCov hLaw G hs hρ V hOrd hV hDisc
  refine ⟨J, hJ, hRead, ?_⟩
  intro i α
  have hRoots := X.bilinearRead_roots_summable_of_discMass k G hρ hReserve V hV hSmall
    (0,e) i i hOrd hDisc
  obtain ⟨hZero, hPositive⟩ := hCanonical i
  refine ⟨X.bilinearRead_hasSum_diagonalOrdinaryOrder_of_summable k (0,e) i hRoots, ?_, ?_⟩
  · rw [hZero hRoots, X.sourceCarry_eq_input_read k hz, item5_bilinearSymbol_zero]
  · intro r
    apply hPositive r
    intro v
    have hSlot := sourceRGRawMarkedSlot_summable_norm_of_discMass G hρ hReserve V hV hSmall
      (X.sourcePrepared k [(0,e)]) hDisc i i (0,e) r v
    have ha : ![(jetBlackLabel i, JetMultiIndex.zero), (jetWhiteLabel i, JetMultiIndex.zero)] =
        (fun l : Fin 2 => (α l, JetMultiIndex.zero)) := by
      funext l
      fin_cases l <;> rfl
    have hChildren : Function.update (fun _ : Fin (r+2) => V.value) v (X.sourcePrepared k [(0,e)]) =
        fun t => if t = v then X.sourcePrepared k [(0,e)] else X.sourcePrepared k [] := by
      funext t
      rw [Function.update_apply, hOrd]
    rw [hChildren, ha] at hSlot
    exact hSlot

private def oneSourceFieldAnchorEquiv (f : ℕ) (hf : 2 ≤ f) :
    (Fin f → Pt) ≃ RGAnchoredPositionTuple (f+1-1) := by
  let E := nativeUVC3LatticeSlots f 1 hf
  let i₀ : Fin f := ⟨0, by omega⟩
  let source : Fin f ⊕ Fin 1 := .inr 0
  let join (x : Fin f → Pt) : Fin f ⊕ Fin 1 → Pt := Sum.elim x (fun _ => 0)
  let anchor (x : Fin f → Pt) (i : Fin (f+1-1+1)) :=
    join x (E i) - x i₀
  let recover (y : RGAnchoredPositionTuple (f+1-1)) (i : Fin f) :=
    y.val (E.symm (.inl i)) - y.val (E.symm source)
  have hzero : E 0 = .inl i₀ := nativeUVC3LatticeSlots_zero f 1 hf
  refine ⟨fun x => ⟨anchor x, by simp only [anchor, hzero, join, Sum.elim_inl, sub_self]; rfl⟩, recover, ?_, ?_⟩
  · intro x
    funext i
    simp [recover, anchor, join, source]
  · intro y
    apply Subtype.ext
    funext i
    have hroot : E.symm (.inl i₀) = 0 := by rw [← hzero, Equiv.symm_apply_apply]
    change join (recover y) (E i) - recover y i₀ = y.val i
    have hz := y.property
    rcases h : E i with l | r
    · have he : E.symm (.inl l) = i := by rw [← h, Equiv.symm_apply_apply]
      simp [join, recover, hroot, hz, he]
    · have hr : r = 0 := Subsingleton.elim _ _
      have he : E.symm source = i := by
        change E.symm (.inr (0 : Fin 1)) = i
        rw [← hr, ← h, Equiv.symm_apply_apply]
      simp [join, recover, hroot, hz, he]

private theorem oneSourceOriginArea_le_steiner
    (κ σ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hσ : κ * Real.sqrt s ≤ 2 * σ)
    (f : ℕ) (hf : 2 ≤ f) (x : Fin f → Pt) :
    let y := (oneSourceFieldAnchorEquiv f hf x).val
    ENNReal.ofReal (sourceAnchoredAreaWeight κ s 0 x) ≤
      ENNReal.ofReal ((s^2)⁻¹) *
        referencePlanar_steinerWeight σ (fun i => rgIntegerDisplacement (y i)) := by
  intro y
  let q : Fin (f + 1) → Pt := Fin.cons 0 x
  let X := Finset.univ.image (fun i => rgIntegerDisplacement (y i))
  let len := referenceUV_steinerLength X
  let root : Fin f := ⟨0, by omega⟩
  let E := nativeUVC3LatticeSlots f 1 hf
  have hlen : 0 ≤ len :=
    referenceUV_steinerLength_nonneg X (Finset.univ_nonempty.image _)
  have hmem (l : Fin (f + 1)) : rgIntegerDisplacement (q l - x root) ∈ X := by
    refine Fin.cases ?_ (fun i => ?_) l
    · refine Finset.mem_image.mpr ⟨E.symm (.inr 0), Finset.mem_univ _, ?_⟩
      simp [q, y, oneSourceFieldAnchorEquiv, E, root]
    · refine Finset.mem_image.mpr ⟨E.symm (.inl i), Finset.mem_univ _, ?_⟩
      simp [q, y, oneSourceFieldAnchorEquiv, E, root]
  have hpair (i j : Fin (f + 1)) :
      ‖rgIntegerDisplacement (q i - q j)‖ ≤ len^2 := by
    have h := referenceUV_sqrt_dist_le_steinerLength (hmem i) (hmem j)
    rw [dist_eq_norm, ← rgIntegerDisplacement_sub',
      sub_sub_sub_cancel_right] at h
    nlinarith [Real.sq_sqrt (norm_nonneg (rgIntegerDisplacement (q i - q j))),
      Real.sqrt_nonneg ‖rgIntegerDisplacement (q i - q j)‖]
  have hdiam : (jetPositionDiameter q : ℝ) ≤ len^2 := by
    have h : jetPositionDiameter q ≤ ⟨len^2, sq_nonneg len⟩ := by
      unfold jetPositionDiameter
      exact Finset.sup_le fun ij _ => hpair ij.1 ij.2
    exact h
  have hexp : κ * Real.sqrt (s * jetPositionDiameter q) ≤ 2 * σ * len := by
    rw [Real.sqrt_mul hs]
    calc _ ≤ (κ * Real.sqrt s) * Real.sqrt (len^2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiam) (Real.sqrt_nonneg _)) hκ
      _ ≤ _ := by
          rw [Real.sqrt_sq hlen]
          exact mul_le_mul_of_nonneg_right hσ hlen
  unfold sourceAnchoredAreaWeight jetPositionWeight
  change ENNReal.ofReal ((s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * jetPositionDiameter q))) ≤ _
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl ?_
  change ENNReal.ofReal (Real.exp _) ≤
    ENNReal.ofReal ((1 + Metric.diam (X : Set (ℝ × ℝ)))^2 * Real.exp (2 * σ * len))
  refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr hexp).trans ?_)
  exact le_mul_of_one_le_left (Real.exp_pos _).le
    (by nlinarith [Metric.diam_nonneg (s := (X : Set (ℝ × ℝ)))])

/-- A common lower sampling radius and upper inverse-chart bound price
the one-source slice before the chart or the UV degree price is chosen. -/
theorem routeBReferenceUVMeasure_oneSourceMass_le_of_radiusFloor
    (sFloor η L : ℝ) (hFloor : 0 < sFloor) (hη : 0 < η) (hL : 1 ≤ L) :
    ∃ (B κ₀ : ℝ), 0 < B ∧ 0 < κ₀ ∧
      ∀ (a price : ℝ), 0 < a → 0 < price →
      let a' := a / B
      let K := ENNReal.ofReal (L^(2 : ℕ)) * ENNReal.ofReal B * (ENNReal.ofReal price)⁻¹
      0 < a' ∧ K ≠ ⊤ ∧
      ∀ (G : AdaptedInfraredCutoffData) (b : ℝ),
      sFloor ≤ jetEnlargedSamplingRadius G 0 → sFloor ≤ b → 2 * b < Real.pi →
      ‖(nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
        (packet7C3PositionScale_pos G)).symm.toContinuousLinearMap‖ ≤ L →
      ∀ κ τ s : ℝ, 0 ≤ κ → κ ≤ κ₀ → 0 ≤ τ → 0 ≤ s → τ * Real.sqrt s ≤ 2 * κ →
      ∀ (g : ℝ) (V : RouteBReferenceOrders)
        (hfin : ∀ (f : ℕ) (hf : 2 ≤ f) (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool),
          (∑' r : ℕ, (((g : ℂ) / (packet7C3Parameters G).discriminant)^r •
            V f 1 hf χ α r).variation Set.univ) ≠ ⊤) (γ : ℝ),
        ‖(g : ℂ) / (packet7C3Parameters G).discriminant‖ ≤ γ →
        (∀ f hf χ α r, ∀ᵐ u ∂(V f 1 hf χ α r).variation, u (.inl ⟨0, by omega⟩) = 0) →
        ∀ C : ℝ≥0∞,
          (∑' f : ℕ, ENNReal.ofReal (a^f * price) * ∑' r : ℕ, ENNReal.ofReal (γ^r) *
            (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
              (fun χ α => V f 1 hf χ α r) else 0)) ≤ C →
          (∑' f : ℕ, if hf : 2 ≤ f then ENNReal.ofReal (a'^f) *
            ∑ (χ : Fin 1 → Bool), ∑ (α : Fin f → Bool × Bool),
            ∑' x : Fin f → Pt,
              let y (i : Fin (f+1-1+1)) :=
                Sum.elim x (fun _ => 0) (nativeUVC3LatticeSlots f 1 hf i) - x ⟨0, by omega⟩
              ENNReal.ofReal (sourceAnchoredAreaWeight τ s 0 x) *
                ‖routeBReferenceMixedSample G f 1 hf b
                  (routeBReferenceUVMeasure G g V f 1 hf χ α (hfin f hf χ α)) y‖ₑ
            else 0) ≤ (ENNReal.ofReal ((s^(2 : ℕ))⁻¹) * K) * C := by
  obtain ⟨B, κ₀, hB, hκ₀, hUniform⟩ :=
    routeBReferenceUVMeasure_mixedSample_weighted_le_of_radiusFloor sFloor η L hFloor hη hL
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro a price ha hPrice a' K
  have hPrice0 : ENNReal.ofReal price ≠ 0 := (ENNReal.ofReal_pos.mpr hPrice).ne'
  refine ⟨div_pos ha hB,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr hPrice0), ?_⟩
  intro G b hField hSource hbπ hMap
  have hRows := hUniform G b hField hSource hbπ hMap
  intro κ τ s hκ hκc hτ hs hRate g V hfin γ hg hPin C hMass
  let T := ENNReal.ofReal ((s^(2 : ℕ))⁻¹)
  refine le_trans ?_ (mul_le_mul' le_rfl hMass)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f => ?_
  split_ifs with hf
  · let p (r : ℕ) := ENNReal.ofReal (γ^r)
    let W (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool) (r : ℕ) :=
      ∫⁻ u, referencePlanar_steinerWeight η u ∂(V f 1 hf χ α r).variation
    let Q (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool) :=
      ∑' r, p r * W χ α r
    have hSum : (∑ χ, ∑ α, Q χ α) =
        ∑' r, p r * nativeUVFamilyMass (referencePlanar_steinerWeight η)
          (fun χ α => V f 1 hf χ α r) := by
      simp only [Q, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      exact tsum_congr fun r => by simp only [nativeUVFamilyMass, W, Finset.mul_sum]
    have hF (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool) :=
      hRows κ hκ hκc f 1 hf g V χ α (hfin f hf χ α) (hPin f hf χ α)
    have hP (r : ℕ) : ENNReal.ofReal (‖(g : ℂ) / (packet7C3Parameters G).discriminant‖^r) ≤
        p r := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hg _)
    let F := ENNReal.ofReal (B^(f+1)) * ENNReal.ofReal (L^(2 : ℕ))
    have hEach (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool) :
        (∑' y : RGAnchoredPositionTuple (f+1-1),
          referencePlanar_steinerWeight κ (fun i => rgIntegerDisplacement (y.val i)) *
          ‖routeBReferenceMixedSample G f 1 hf b
            (routeBReferenceUVMeasure G g V f 1 hf χ α (hfin f hf χ α)) y.val‖ₑ) ≤ F * Q χ α := by
      refine (hF χ α).trans ?_
      simp only [Nat.add_sub_cancel, F, Q, mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (ENNReal.tsum_le_tsum fun r => mul_le_mul' (hP r) le_rfl))
    let E := oneSourceFieldAnchorEquiv f hf
    let M (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool) :=
      routeBReferenceUVMeasure G g V f 1 hf χ α (hfin f hf χ α)
    let R (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool) (y : RGAnchoredPositionTuple (f+1-1)) :=
      referencePlanar_steinerWeight κ (fun i => rgIntegerDisplacement (y.val i)) *
        ‖routeBReferenceMixedSample G f 1 hf b (M χ α) y.val‖ₑ
    have hOrigin (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool) :
        (∑' x : Fin f → Pt, ENNReal.ofReal (sourceAnchoredAreaWeight τ s 0 x) *
          ‖routeBReferenceMixedSample G f 1 hf b (M χ α) (E x).val‖ₑ) ≤
        (T * F) * Q χ α := by
      calc
        _ ≤ ∑' x : Fin f → Pt, T * R χ α (E x) := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          rw [← mul_assoc]
          exact mul_le_mul' (oneSourceOriginArea_le_steiner τ κ s hτ hs hRate f hf x) le_rfl
        _ = T * ∑' y, R χ α y := by rw [ENNReal.tsum_mul_left, E.tsum_eq]
        _ ≤ (T * F) * Q χ α := by
          rw [mul_assoc]
          exact mul_le_mul' le_rfl (hEach χ α)
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum
      fun α _ => hOrigin χ α)).trans_eq ?_
    simp only [← Finset.mul_sum, hSum]
    have hCoeff : ENNReal.ofReal ((a/B)^f) * F = K * ENNReal.ofReal (a^f * price) := by
      have hap : 0 ≤ a/B := (div_pos ha hB).le
      have haPow : 0 ≤ a^f := pow_nonneg ha.le _
      have hFactor : (a/B)^f * B^(f+1) = a^f * B := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hB.ne']
      let c := ENNReal.ofReal (L^(2 : ℕ))
      let p := ENNReal.ofReal price
      have hInv : p⁻¹ * p = 1 := ENNReal.inv_mul_cancel hPrice0 ENNReal.ofReal_ne_top
      change ENNReal.ofReal ((a/B)^f) * (ENNReal.ofReal (B^(f+1)) * c) =
        (c * ENNReal.ofReal B * p⁻¹) * ENNReal.ofReal (a^f * price)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hap _), hFactor,
        ENNReal.ofReal_mul haPow, ENNReal.ofReal_mul haPow]
      calc
        _ = (ENNReal.ofReal (a^f) * ENNReal.ofReal B * c) * (p⁻¹ * p) := by rw [hInv, mul_one]
        _ = _ := by
          change (ENNReal.ofReal (a^f) * ENNReal.ofReal B * c) * (p⁻¹ * p) =
            (c * ENNReal.ofReal B * p⁻¹) * (ENNReal.ofReal (a^f) * p)
          ac_rfl
    let H := ∑' r, p r * nativeUVFamilyMass (referencePlanar_steinerWeight η)
      (fun χ α => V f 1 hf χ α r)
    change ENNReal.ofReal ((a/B)^f) * ((T * F) * H) =
      (T * K) * (ENNReal.ofReal (a^f * price) * H)
    calc
      _ = T * (ENNReal.ofReal ((a/B)^f) * F) * H := by ac_rfl
      _ = _ := by rw [hCoeff]; ac_rfl
  · exact zero_le

/-- On the compact family's one-source slice, summing the mixed sampled
rows over the complete field degree and the ordered labels preserves
the continuum budget at a reduced field degree price. -/
theorem routeBReferenceUVMeasure_oneSourceMass_le_of_compactMass
    (G : AdaptedInfraredCutoffData) (b : ℝ) (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (η a price : ℝ) (hη : 0 < η) (ha : 0 < a) (hPrice : 0 < price) :
    ∃ (a' κ₀ : ℝ) (K : ℝ≥0∞), 0 < a' ∧ 0 < κ₀ ∧ K ≠ ⊤ ∧
      ∀ κ τ s : ℝ, 0 ≤ κ → κ ≤ κ₀ → 0 ≤ τ → 0 ≤ s → τ * Real.sqrt s ≤ 2 * κ →
      ∀ (g : ℝ) (V : RouteBReferenceOrders)
        (hfin : ∀ (f : ℕ) (hf : 2 ≤ f) (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool),
          (∑' r : ℕ, (((g : ℂ) / (packet7C3Parameters G).discriminant)^r •
            V f 1 hf χ α r).variation Set.univ) ≠ ⊤) (γ : ℝ),
        ‖(g : ℂ) / (packet7C3Parameters G).discriminant‖ ≤ γ →
        (∀ f hf χ α r, ∀ᵐ u ∂(V f 1 hf χ α r).variation, u (.inl ⟨0, by omega⟩) = 0) →
        ∀ C : ℝ≥0∞,
          (∑' f : ℕ, ENNReal.ofReal (a^f * price) * ∑' r : ℕ, ENNReal.ofReal (γ^r) *
            (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
              (fun χ α => V f 1 hf χ α r) else 0)) ≤ C →
          (∑' f : ℕ, if hf : 2 ≤ f then ENNReal.ofReal (a'^f) *
            ∑ (χ : Fin 1 → Bool), ∑ (α : Fin f → Bool × Bool),
            ∑' x : Fin f → Pt,
              let y (i : Fin (f+1-1+1)) :=
                Sum.elim x (fun _ => 0) (nativeUVC3LatticeSlots f 1 hf i) - x ⟨0, by omega⟩
              ENNReal.ofReal (sourceAnchoredAreaWeight τ s 0 x) *
                ‖routeBReferenceMixedSample G f 1 hf b
                  (routeBReferenceUVMeasure G g V f 1 hf χ α (hfin f hf χ α)) y‖ₑ
            else 0) ≤ (ENNReal.ofReal ((s^(2 : ℕ))⁻¹) * K) * C := by
  obtain ⟨hF, _⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0
  let inv := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  let L := max 1 ‖inv.toContinuousLinearMap‖
  obtain ⟨B, κ₀, _, hκ₀, h⟩ :=
    routeBReferenceUVMeasure_oneSourceMass_le_of_radiusFloor (min (jetEnlargedSamplingRadius G 0) b)
      η L (lt_min hF hb) hη (le_max_left _ _)
  obtain ⟨ha', hK, hRows⟩ := h a price ha hPrice
  exact ⟨a / B, κ₀, _, ha', hκ₀, hK,
    hRows G b (min_le_left ..) (min_le_right ..) hbπ (le_max_right ..)⟩

private theorem sourceDisc_antisymmetrize_le (κ ρ s : ℝ) (F : Raw) :
    (∑' z : HmsosSampledSourceCoefficient,
      ENNReal.ofReal (hmsosSampledSourceDiscWeight κ ρ s 0 z) *
        ‖jetAntisymmetrize F z.1 z.2.1 z.2.2‖ₑ) ≤
    ∑' z : HmsosSampledSourceCoefficient,
      ENNReal.ofReal (hmsosSampledSourceDiscWeight κ ρ s 0 z) * ‖F z.1 z.2.1 z.2.2‖ₑ := by
  simp only [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun n => ?_
  let Z := (Fin n → JetLeg) × (Fin n → Pt)
  let W (z : Z) := ENNReal.ofReal (hmsosSampledSourceDiscWeight κ ρ s 0 ⟨n,z⟩)
  let E (π : Equiv.Perm (Fin n)) : Z ≃ Z :=
    (jetOccurrencePermute π).prodCongr (jetOccurrencePermute π)
  let T (z : Z) := W z * ‖F n z.1 z.2‖ₑ
  let v : ℝ≥0∞ := (n.factorial : ℝ≥0∞)⁻¹
  have hPerm (π : Equiv.Perm (Fin n)) (z : Z) : W (E π z) = W z := by
    change ENNReal.ofReal (hmsosSampledSourceDiscWeight κ ρ s 0 ⟨n,z.1 ∘ π,z.2 ∘ π⟩) = _
    simp only [W, hmsosSampledSourceDiscWeight, jetWordOrder_comp, sourceAnchoredAreaWeight_permute]
  have hPoint (z : Z) :
      W z * ‖jetAntisymmetrize F n z.1 z.2‖ₑ ≤ v * ∑ π, T (E π z) := by
    refine (mul_le_mul' le_rfl (jetAntisymmetrize_enorm_le F n z.1 z.2)).trans_eq ?_
    simp only [T, hPerm, ← Finset.mul_sum, v]
    ac_rfl
  calc
    _ ≤ ∑' z, v * ∑ π, T (E π z) := ENNReal.tsum_le_tsum hPoint
    _ = _ := by
      rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      simp only [fun π => (E π).tsum_eq T, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, v]
      rw [ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (by simp), one_mul]

private theorem routeBOrderedSource_disc_enorm_le
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r : ℕ, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      V f m hf χ α r).variation Set.univ) ≠ ⊤)
    (τ a' : ℝ) (ha' : 0 < a') (e : Fin 3) :
    let G := physicalNativeShellChart A
    let width := packet7InitialRadius G / 2
    let s := infraredScale G.shell 0
    let ρ := a' * (width / s)
    let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
    let F := routeBReferencePhaseZeroOrderedSource G b g c W ((0,e), [])
    let C := ∑ χ : Fin 1 → Bool, ‖c e (referenceLatticeOrientedFlavor G (if χ 0 then 0 else 1)) /
      ((s : ℂ) * Weak51.packet9InitialDensity G g (if χ 0 then 1 else -1))‖ₑ
    (∑' z : HmsosSampledSourceCoefficient,
      ENNReal.ofReal (hmsosSampledSourceDiscWeight τ ρ s 0 z) * ‖F z.1 z.2.1 z.2.2‖ₑ) ≤
    (ENNReal.ofReal (width^2) * C) *
      ∑' f : ℕ, if hf : 2 ≤ f then ENNReal.ofReal (a'^f) *
        ∑ χ : Fin 1 → Bool, ∑ α : Fin f → Bool × Bool,
          ∑' x : Fin f → Pt,
            ENNReal.ofReal (sourceAnchoredAreaWeight τ s 0 x) *
            ‖routeBReferenceMixedSample G f 1 hf b (W f 1 hf χ α)
              (fun i => Sum.elim x (fun _ => 0) (nativeUVC3LatticeSlots f 1 hf i) -
                x ⟨0, by omega⟩)‖ₑ
        else 0 := by
  classical
  intro G width s ρ W F C
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have hw : 0 < width := packet7C3PositionScale_pos G
  have hρ : 0 < ρ := mul_pos ha' (div_pos hw hs)
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  split_ifs with hn
  · let Z := (Fin n → JetLeg) × (Fin n → Pt)
    let Good : Set Z := {z | ∀ i, (z.1 i).2 = JetMultiIndex.zero}
    let S (z : Z) := ENNReal.ofReal (hmsosSampledSourceDiscWeight τ ρ s 0 ⟨n,z⟩) * ‖F n z.1 z.2‖ₑ
    have hSupport : Function.support S ⊆ Good := by
      intro z hz
      by_contra hbad
      apply hz
      have hz' : ¬ ∀ i, (z.1 i).2 = JetMultiIndex.zero := hbad
      simp [S, F, routeBReferencePhaseZeroOrderedSource, hz']
    rw [← tsum_subtype_eq_of_support_subset hSupport]
    let E : Good ≃ ((Fin n → Bool × Bool) × (Fin n → Pt)) :=
      { toFun := fun z => (packet7C3SeedLabelEquiv G n
          (fun i => referenceTorus_jetToLabel (z.val.1 i).1),z.val.2)
        invFun := fun u => ⟨(fun i => (referenceTorus_labelEquiv
          ((packet7C3SeedLabelEquiv G n).symm u.1 i),JetMultiIndex.zero),u.2),fun _ => rfl⟩
        left_inv := by
          intro z
          apply Subtype.ext
          refine Prod.ext ?_ rfl
          funext i
          refine Prod.ext ?_ (z.property i).symm
          exact congrArg (fun a => referenceTorus_labelEquiv (a i))
            ((packet7C3SeedLabelEquiv G n).symm_apply_apply
              (fun j => referenceTorus_jetToLabel (z.val.1 j).1)) |>.trans
              (referenceTorus_labelEquiv.apply_symm_apply _)
        right_inv := by
          intro z
          refine Prod.ext ?_ ?_
          · change packet7C3SeedLabelEquiv G n (fun i => referenceTorus_labelEquiv.symm
              (referenceTorus_labelEquiv ((packet7C3SeedLabelEquiv G n).symm z.1 i))) = z.1
            simp
          · rfl }
    let f (χ : Fin 1 → Bool) (α : Fin n → Bool × Bool) (x : Fin n → Pt) :=
      ENNReal.ofReal (sourceAnchoredAreaWeight τ s 0 x) *
        ‖routeBReferenceMixedSample G n 1 hn b (W n 1 hn χ α)
          (fun i => Sum.elim x (fun _ => 0) (nativeUVC3LatticeSlots n 1 hn i) -
            x ⟨0, by omega⟩)‖ₑ
    let Price := (ENNReal.ofReal (width^2) * C) * ENNReal.ofReal (a'^n)
    have hPoint (z : Good) : S z.val ≤ Price * ∑ χ, f χ (E z).1 z.val.2 := by
      unfold S F routeBReferencePhaseZeroOrderedSource
      split_ifs with h
      · let a (χ : Fin 1 → Bool) : ℂ := c e (referenceLatticeOrientedFlavor G (if χ 0 then 0 else 1)) /
            ((s : ℂ) * Weak51.packet9InitialDensity G g (if χ 0 then 1 else -1))
        let K (χ : Fin 1 → Bool) := routeBReferenceMixedSample G n 1 hn b (W n 1 hn χ (E z).1)
          (fun i => Sum.elim z.val.2 (fun _ => 0) (nativeUVC3LatticeSlots n 1 hn i) -
            z.val.2 ⟨0, by omega⟩)
        have hF :
            ‖((n.factorial : ℂ) * (packet7C3SeedPhysicalFactor G n : ℂ)) *
                ∑ χ, a χ * K χ‖ₑ ≤
              (n.factorial : ℝ≥0∞) * ENNReal.ofReal (packet7C3SeedPhysicalFactor G n) *
                (C * ∑ χ, ‖K χ‖ₑ) := by
          have hpos : 0 ≤ packet7C3SeedPhysicalFactor G n := by
            unfold packet7C3SeedPhysicalFactor
            positivity
          have hFactorial : ‖(n.factorial : ℂ)‖ₑ = (n.factorial : ℝ≥0∞) := by
            rw [← ofReal_norm, Complex.norm_natCast]
            simp
          have hPhysical : ‖(packet7C3SeedPhysicalFactor G n : ℂ)‖ₑ =
              ENNReal.ofReal (packet7C3SeedPhysicalFactor G n) := by
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
          rw [enorm_mul, enorm_mul, hFactorial, hPhysical]
          refine mul_le_mul' le_rfl ((enorm_sum_le _ _).trans ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [enorm_mul]
          refine mul_le_mul' ?_ le_rfl
          change ‖a χ‖ₑ ≤ ∑ χ', ‖a χ'‖ₑ
          exact Finset.single_le_sum (f := fun χ' => ‖a χ'‖ₑ) (fun _ _ => zero_le)
            (Finset.mem_univ χ)
        have hOrder : jetWordOrder z.val.1 = 0 := by
          have hZ (i : Fin n) : (z.val.1 i).2 = JetMultiIndex.zero := z.property i
          simp only [jetWordOrder, hZ]
          simp [JetMultiIndex.order, JetMultiIndex.zero]
        have hPrice : (ρ * Real.sqrt s)^n * packet7C3SeedPhysicalFactor G n =
            width^2 * a'^n := by
          unfold packet7C3SeedPhysicalFactor
          change (ρ * Real.sqrt s)^n * (width^2 * (Real.sqrt s / width)^n) = _
          have he : (ρ * Real.sqrt s) * (Real.sqrt s / width) = a' := by
            dsimp only [ρ]
            field_simp [hs.ne', hw.ne']
            exact Real.sq_sqrt hs.le
          rw [mul_left_comm, ← mul_pow, he]
        -- Combine the bound with the disc's inverse factorial here.
        have hfac : ENNReal.ofReal (n.factorial : ℝ) = (n.factorial : ℝ≥0∞) := by simp
        have hNum : (0 : ℝ) ≤ (ρ * Real.sqrt s)^n := by positivity
        have hArea : 0 ≤ sourceAnchoredAreaWeight τ s 0 z.val.2 := by
          unfold sourceAnchoredAreaWeight jetPositionWeight
          positivity
        have hDisc :
            ENNReal.ofReal (hmsosSampledSourceDiscWeight τ ρ s 0 ⟨n,z.val⟩) =
              ((n.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((ρ * Real.sqrt s)^n)) *
                ENNReal.ofReal (sourceAnchoredAreaWeight τ s 0 z.val.2) := by
          simp only [hmsosSampledSourceDiscWeight, hOrder, pow_zero, mul_one]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
            hfac, div_eq_mul_inv, mul_comm (ENNReal.ofReal ((ρ * Real.sqrt s)^n))]
        rw [hDisc]
        have hh := mul_le_mul' (a := ENNReal.ofReal (hmsosSampledSourceDiscWeight τ ρ s 0 ⟨n,z.val⟩))
          le_rfl hF
        rw [hDisc] at hh
        have hEdge (i : Fin 1) : ([(0,e)] : List CoefficientRgEdge).get i = (0,e) := by
          fin_cases i
          rfl
        have hAnchor : anchor ∘ ([(0,e)] : List CoefficientRgEdge).get =
            (fun _ : Fin 1 => (0 : Pt)) := by
          funext i
          rw [Function.comp_apply, hEdge]
          rfl
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.factorial_one,
          Nat.cast_one, mul_one]
        have hProd (q : Fin (0+1) → ℂ) : (∏ i, q i) = q 0 := Fin.prod_univ_one q
        simp only [hProd, hEdge, hAnchor]
        refine hh.trans ?_
        simp only [Price, f, ← Finset.mul_sum]
        have he := ENNReal.inv_mul_cancel (a := (n.factorial : ℝ≥0∞))
          (by exact_mod_cast n.factorial_ne_zero) (by simp)
        calc
          _ = ((n.factorial : ℝ≥0∞)⁻¹ * (n.factorial : ℝ≥0∞)) *
              ((ENNReal.ofReal ((ρ * Real.sqrt s)^n) *
                ENNReal.ofReal (packet7C3SeedPhysicalFactor G n)) *
                (ENNReal.ofReal (sourceAnchoredAreaWeight τ s 0 z.val.2) * (C * ∑ χ, ‖K χ‖ₑ))) := by ac_rfl
          _ ≤ _ := by
            rw [he, one_mul, ← ENNReal.ofReal_mul hNum, hPrice,
              ENNReal.ofReal_mul (sq_nonneg width)]
            exact le_of_eq (by ac_rfl)
      · simp
      · simp
    calc
      _ ≤ ∑' z : Good, Price * ∑ χ, f χ (E z).1 z.val.2 := ENNReal.tsum_le_tsum hPoint
      _ = _ := by
        rw [← E.symm.tsum_eq]
        simp only [E.apply_symm_apply]
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        simp only [ENNReal.tsum_prod', tsum_fintype, Price, f]
        ac_rfl
  · simp [F, routeBReferencePhaseZeroOrderedSource, hn]

/-- The restored singleton inherits any prescribed incoming degree
price covered by the pinned sampled mass after field normalization. -/
theorem routeBRestoredInitialOrdinaryQuartic_seedDiscMass_of_sampledRows
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (τ ρ a' : ℝ) (hρ : 0 < ρ) (ha' : 0 < a')
    (e : Fin 3) :
    let G := physicalNativeShellChart A
    let s := infraredScale G.shell 0
    let width := packet7InitialRadius G / 2
    let R := a' * (width / s)
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    ρ ≤ R / 2 →
    ‖(1 + nativeStepRatio G g 0)⁻¹‖ ≤ 2 →
    (∑' f : ℕ, if hf : 2 ≤ f then ENNReal.ofReal (a'^f) *
      ∑ (χ : Fin 1 → Bool), ∑ (α : Fin f → Bool × Bool),
      ∑' x : Fin f → Pt,
        let y (i : Fin (f+1-1+1)) :=
          Sum.elim x (fun _ => 0) (nativeUVC3LatticeSlots f 1 hf i) - x ⟨0, by omega⟩
        ENNReal.ofReal (sourceAnchoredAreaWeight τ s 0 x) *
          ‖routeBReferenceMixedSample G f 1 hf b
            (routeBReferenceUVMeasure G g V f 1 hf χ α (hfin f 1 hf χ α)) y‖ₑ
      else 0) ≠ ⊤ →
    Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight τ ρ s 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖ := by
  intro G s width R X hPrice hDiv hRows
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have hOrd := routeBOrderedSource_disc_enorm_le A b g (-c) V hfin τ a' ha' e
  have hordFin := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr fun _ _ => enorm_ne_top)) hRows) hOrd
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  let F := routeBReferencePhaseZeroOrderedSource G b g (-c) W ((0,e), [])
  let v : ℂ := (1 + nativeStepRatio G g 0)⁻¹
  have hField : X.sourcePrepared 0 [(0,e)] =
      sourceRGRawNormalize (1 + nativeStepRatio G g 0) (jetAntisymmetrize F) := by
    rw [Item5PrimitivePrefix.sourcePrepared_zero_eq_endpoint _ rfl]
    funext n l x
    change (routeBTaylorSeed (packet8RouteBReferencePhaseZeroRun A b g (-c) V hfin)).initial
      ((0,e),[]) n l x = _
    simp [routeBTaylorSeed, packet8RouteBReferencePhaseZeroRun, F, W, G,
      routeBReferencePhaseZeroSource, routeBSourceEndpoint, sourceRGRawNormalize]
  rw [hField]
  refine Summable.of_enorm (ne_top_of_le_ne_top
    (ne_top_of_le_ne_top hordFin (sourceDisc_antisymmetrize_le τ R s F)) ?_)
  refine ENNReal.tsum_le_tsum fun z => ?_
  let n := z.1
  let w (r : ℝ) := hmsosSampledSourceDiscWeight τ r s 0 z
  have hNonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ w r := by
    unfold w hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hSc : ‖v ^ (n/2)‖ ≤ (2 : ℝ)^n := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hDiv _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
  have hScale : w ρ * ‖v ^ (n/2)‖ ≤ w R := by
    refine (mul_le_mul_of_nonneg_left hSc (hNonneg ρ hρ.le)).trans ?_
    unfold w hmsosSampledSourceDiscWeight
    have hPower : (ρ * Real.sqrt s)^n * 2^n ≤ (R * Real.sqrt s)^n := by
      rw [← mul_pow]
      have hρ2 : 2 * ρ ≤ R := by linarith only [hPrice]
      apply pow_le_pow_left₀ (by positivity)
      calc
        ρ * Real.sqrt s * 2 = (2 * ρ) * Real.sqrt s := by ring
        _ ≤ R * Real.sqrt s := mul_le_mul_of_nonneg_right hρ2 (Real.sqrt_nonneg _)
    change (((ρ * Real.sqrt s)^n / (n.factorial : ℝ)) * s^jetWordOrder z.2.1 *
        sourceAnchoredAreaWeight τ s 0 z.2.2) * 2^n ≤
      (R * Real.sqrt s)^n / (n.factorial : ℝ) * s^jetWordOrder z.2.1 *
        sourceAnchoredAreaWeight τ s 0 z.2.2
    convert mul_le_mul_of_nonneg_right hPower
      (show 0 ≤ (n.factorial : ℝ)⁻¹ * s^jetWordOrder z.2.1 *
        sourceAnchoredAreaWeight τ s 0 z.2.2 from by
          unfold sourceAnchoredAreaWeight jetPositionWeight
          positivity) using 1 <;> ring
  change ‖w ρ * ‖v^(n/2) * jetAntisymmetrize F n z.2.1 z.2.2‖‖ₑ ≤
    ENNReal.ofReal (w R) * ‖jetAntisymmetrize F n z.2.1 z.2.2‖ₑ
  rw [norm_mul, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hNonneg ρ hρ.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))),
    ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (hNonneg ρ hρ.le) (norm_nonneg _)), ofReal_norm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hScale) le_rfl

/-- At the compact UV endpoint, the signed restored singleton has a
finite incoming disc mass with one source pinned at the physical origin. -/
theorem routeBRestoredInitialOrdinaryQuartic_seedDiscMass_of_compactMass
    (A : AdaptedInfraredCutoffData) (b : ℝ) (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (η a price : ℝ) (hη : 0 < η) (ha : 0 < a) (hPrice : 0 < price) :
    ∃ (ρ τ : ℝ), 0 < ρ ∧ 0 < τ ∧
      ∀ (g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) (γ : ℝ),
        let G := physicalNativeShellChart A
        let s := infraredScale G.shell 0
        ‖(1 + nativeStepRatio G g 0)⁻¹‖ ≤ 2 →
        ‖(g : ℂ) / (packet7C3Parameters G).discriminant‖ ≤ γ →
        (∀ f hf χ α r, ∀ᵐ u ∂(V f 1 hf χ α r).variation, u (.inl ⟨0, by omega⟩) = 0) →
        ∀ C : ℝ≥0∞, C ≠ ⊤ →
          (∑' f : ℕ, ENNReal.ofReal (a^f * price) * ∑' r : ℕ, ENNReal.ofReal (γ^r) *
            (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
              (fun χ α => V f 1 hf χ α r) else 0)) ≤ C →
          ∀ e : Fin 3,
          let X := (routeBRestoreInitialOrdinaryQuartic A g
            (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
          Summable fun z : HmsosSampledSourceCoefficient =>
            hmsosSampledSourceDiscWeight τ ρ s 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖ := by
  let G := physicalNativeShellChart A
  let s := infraredScale G.shell 0
  let width := packet7InitialRadius G / 2
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have hw : 0 < width := packet7C3PositionScale_pos G
  obtain ⟨a', κ₀, K, ha', hκ₀, hK, hRows⟩ :=
    routeBReferenceUVMeasure_oneSourceMass_le_of_compactMass G b hb hbπ η a price hη ha hPrice
  let R := a' * (width / s)
  let ρ := R / 2
  let τ := κ₀ / Real.sqrt s
  have hR : 0 < R := mul_pos ha' (div_pos hw hs)
  have hρ : 0 < ρ := half_pos hR
  have hτ : 0 < τ := div_pos hκ₀ (Real.sqrt_pos.mpr hs)
  refine ⟨ρ, τ, hρ, hτ, ?_⟩
  intro g c V hfin γ G' s' hDiv hg hp C hC hMass e X
  have hRate : τ * Real.sqrt s ≤ 2 * κ₀ := by
    dsimp only [τ]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hs).ne']
    linarith
  have hSeed := hRows κ₀ τ s hκ₀.le le_rfl hτ.le hs.le hRate
    g V (fun f hf χ α => hfin f 1 hf χ α) γ hg hp C hMass
  have hseedFin := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) hC) hSeed
  exact routeBRestoredInitialOrdinaryQuartic_seedDiscMass_of_sampledRows
    A b g c V hfin τ ρ a' hρ ha' e le_rfl hDiv hseedFin

end TiltedIsing.Impl.RG.Packet3
