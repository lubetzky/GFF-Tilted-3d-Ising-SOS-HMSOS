-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAllDepthChildren
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOwnerImageSum
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSourceRecurrence
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPositiveRadiusSeed
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingSymbol
public import TiltedIsing.Impl.RG.RouteBVacuumAllocationSum
public import TiltedIsing.Impl.RG.DensityMarkedOrdinaryBilinear
import all TiltedIsing.Impl.RG.DensityMarkedOrdinaryBilinear
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMarkedWickMass
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfLocalAction
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalReindex
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceProjectionTransport
import TiltedIsing.Impl.RG.DensityOuterAbsoluteMass
import TiltedIsing.Impl.RG.DensityInitialContractions
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCanonicalMarks
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumProductionSlices
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedLifts
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation
import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroProduction
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceSubwordDependence
import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSuccessor
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun
open scoped ENNReal NNReal

theorem q8Row_of_mass {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hs' : s ≤ 1)
    (hρ : 0 < ρ) (U : Raw) (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖)
    (A : Fin 2 → JetLeg) : Summable (U 2 A) := by
  let f (x : Fin 2 → Pt) := fun l => (A l, x l)
  have hf : Function.Injective f :=
    fun x y h => funext fun l => congrArg Prod.snd (congrFun h l)
  have h := sourceRGRawFixedDegree_anchoredMass_of_discMass hρ hs hs' U hU 2
  have hh := h.comp_injective hf
  exact (sourceRGAnchored_norm_summable hκ hs (n := 2) (X := Fin 2 → Pt)
    (fun x => x) (U 2 A) hh).of_norm

theorem q8StepRows_of_disc {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hs : s ≤ 1) (hρ : 0 < ρ)
    (hr : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hv : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : Raw) (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) (i j : Fin 2) :
    let I := Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)
    let L (K : Raw) := sourceRGRawBilinearReadout K i j
    L (sourceRGRawAdd U (sourceRGRawMarkedContraction g V.value U)) =
      L U + ((∑' z : JetKernelOneStepCanonicalSelfIndex,
        L (sourceRGRawColorContraction g 1 z.datum (fun _ => U))) +
        ∑' t : I, ((t.1 + 2).factorial : ℂ)⁻¹ *
          L (sourceRGRawColorContraction g (t.1+2) t.2.1
            (Function.update (fun _ => V.value) t.2.2 U))) := by
  intro I L
  let A : Fin 2 → JetLeg := ![(jetBlackLabel i, JetMultiIndex.zero),
    (jetWhiteLabel j, JetMultiIndex.zero)]
  have hrow := q8Row_of_mass G.kappa_nonneg G.scale_pos hs hρ U hU A
  have hsq : Real.sqrt (1 / 2 : ℝ) ≤ 11 / 15 := Real.sqrt_le_iff.mpr (by norm_num)
  have hsr : Real.sqrt (1 / 2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4 / 5 := by
    linarith only [hr, hsq]
  have hS := (sourceRGRawSelfCorrection_absoluteMass_le_of_discMass
    G hρ hsr U i j hU).1.of_norm
  have hB := (sourceRGRawMarkedBranching_absoluteMass_le_of_correctionMass
    G hρ hr V hV hv U i j hU).1.of_norm
  have hC : Summable (sourceRGRawMarkedContraction g V.value U 2 A) := hS.add hB
  have hM := (sourceRGRawLocalSeries_le_of_correctionMass G hρ 1
    (by simpa only [inv_one, norm_one] using hr) V hV hv U i j hU).1
  have hT := (sourceRGRawCanonicalLocalTerm_summable_of_countedMass
    g 1 V.value U i j hM).1
  refine (hrow.tsum_add hC).trans (congrArg (L U + ·) ?_)
  refine (sourceRGRawMarkedContraction_bilinearReadout_eq_self_add_canonical
    g V.value U i j hS hB hT).trans ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · have h := sourceRGRawSelfLocalTerm_summable_of_discMass G hρ 1
      (by simpa only [inv_one, norm_one] using hsr) U i j hU
    have he := sourceRGRawSelfLocalTerm_tsum_eq_readout g 1 U i j h
    rw [h.of_norm.tsum_prod] at he
    simpa only [L, sourceRGRawBilinearReadout, sourceRGRawSelfLocalTerm,
      inv_one, one_mul] using he.symm
  · apply tsum_congr
    rintro ⟨r,d,t⟩
    simp only [sourceRGRawCanonicalLocalTerm, inv_one, one_mul, tsum_mul_left,
      L, sourceRGRawBilinearReadout]

theorem q8Marked_of_pair (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (k : ℕ) {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D k κ c₁ cΓ (shells k))
    (hs : infraredScale D.shell k ≤ 1) (hρ : 0 < ρ)
    (hr : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (K V : JetKernel D.shell.p) (U W : Raw) (i j : Fin 2) :
    let s := infraredScale D.shell k
    let g := sourceRGPairing D shells k
    let mass (Y : Raw) := Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖Y z.1 z.2.1 z.2.2‖
    let read (J : JetKernel D.shell.p) (Y : Raw) :=
      sourceRGRawBilinearReadout
        (sourceRGRawAdd Y (sourceRGRawMarkedContraction g J.value Y)) i j
    (sourceRGActionSetoid D k).r K V →
    K.FiniteAt κ ρ s → (c₁ / cΓ) * (K.normAt κ ρ s).toReal ≤ 1 / 2 →
    V.FiniteAt κ ρ s → (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2 →
    mass U → mass W →
    (∀ n, 2 ≤ n → Even n → ∀ φ : JetLowFamily Real.pi n,
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D k) →
      (∑ α, ∑' x, U n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W n α x * ∏ l, φ.jetValue l (α l) (x l)) →
    read K U = read V W := by
  intro s g mass read hA hK hk hV hv hU hW hp
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  have hz : (0 : ℂ) ∈ jetAdaptedLowRegion D k := by
    change momentumNorm (D.A (0 : ℝ × ℝ)) ≤ 2 * s
    rw [map_zero]
    simpa [momentumNorm] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) G.scale_pos.le
  refine (q8StepRows_of_disc G hs hρ hr K hK hk U hU i j).trans
    (Eq.trans ?_ (q8StepRows_of_disc G hs hρ hr V hV hv W hW i j).symm)
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · exact congrFun (congrFun (sourceRGRawBilinearReadout_eq_of_fullLowPairing U W
      Real.pi_pos.le hz (hp 2 le_rfl (by decide))) i) j
  · apply tsum_congr
    intro z
    have h := hmsosSampledOneSourceColorContraction_bilinearReadout_eq_of_discMass
      D shells k hρ hs H (r := 0) z.datum 0 V hV U W hU hW
      (hp _ (by omega) (z.datum.even 0)) i j
    have hslot (Y : Raw) : Function.update (fun _ : Fin 1 => V.value) 0 Y = fun _ => Y := by
      funext t
      rw [Fin.eq_zero t, Function.update_self]
    simpa only [hslot] using h
  · apply tsum_congr
    rintro ⟨r,d,t⟩
    exact congrArg (((r+2).factorial : ℂ)⁻¹ * ·)
      ((sourceRGRawColorContraction_bilinearReadout_eq_of_markedDiscMass_and_ordinaryAction
        D shells k H hs hρ (r := r+1) d t hA hK hV U hU i j).trans
       (hmsosSampledOneSourceColorContraction_bilinearReadout_eq_of_discMass
        D shells k hρ hs H (r := r+1) d t V hV U W hU hW (hp _ (by omega) (d.even t)) i j))

open Classical

theorem q8Root_of_allocations {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U V : SourceWord → Raw) (e : SourceWord) (hne : e ≠ []) {r : ℕ}
    (c : SourceRGVacuumColorDatum (r+1)) :
    let S := (Finset.univ : Finset (Finset (Fin (r+1)))).filter Finset.Nonempty
    let O := Fin e.length → Fin (r+1)
    let Z := BulkVacuumOccurrences c
    let J := JetKernelOneStepWickHistories c.family.blackVertex c.family.whiteVertex
    let R (o : O) (a : Z × J) := bulkVacuumBBFRow g V e ⟨r,c,o,a.1,a.2⟩
    ∀ N : (Σ _ : S, Z) → ℂ, Summable N →
    (∀ o, Summable (fun a => ‖R o a‖)) →
    (∀ o : O, sourceRGVacuumContraction g (r+1) c (fun i => U (subword e o i)) =
      sourceRGVacuumContraction g (r+1) c (fun i => V (subword e o i))) →
    (∀ (M : S) (z : Z), N ⟨M,z⟩ =
      ∑ o ∈ Finset.univ.filter (fun o : O => ∀ i, i ∈ M.val ↔ ∃ l, o l = i),
        ∑ h : J, R o (z,h)) →
    connectedScalarRoot g U e ⟨r,c⟩ = ∑' v, N v := by
  intro S O Z J R N hn hm hslot hTaylor
  let F (o : O) := ((r+1).factorial : ℂ)⁻¹ * (e.length.factorial : ℂ)⁻¹ *
    (∏ i, ((subword e o i).length.factorial : ℂ))
  have hsum (o : O) :
      HasSum (fun z : Z => ∑ h : J, R o (z,h))
        (F o * (jetKernelOneStepDatumNormalization c.family *
          ∑' z, sourceRGVacuumForestRow g c (fun i => U (subword e o i)) z)) := by
    rw [← sourceRGVacuumContraction_eq_forest, hslot]
    have h := bulkVacuumBBFRow_hasSum_fixedAllocation_of_summable g V e r c o (hm o)
    have ha : Summable (R o) := (hm o).of_norm
    refine (ha.prod.hasSum_iff.mpr (ha.tsum_prod.symm.trans h.tsum_eq)).congr_fun ?_
    intro z
    exact (tsum_fintype _).symm
  rw [connectedScalarRoot_owner_forest_expansion_by_image g U c e hne,
    hn.tsum_sigma, tsum_fintype, Finset.mul_sum, ← Finset.sum_coe_sort S]
  apply Finset.sum_congr rfl
  intro M _
  simp_rw [hTaylor]
  rw [Summable.tsum_finsetSum (fun o _ => (hsum o).summable), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [(hsum o).tsum_eq]
  exact (mul_assoc _ _ _).symm

variable {F : Weak51.Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
  (T : Packet8NativeTrajectoryAt hb hx w d)

theorem q8YRestore_of_pair (hT : T.IsMatched) (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds T.native k κ c₁ cΓ (T.shells k))
    (hs : infraredScale T.native.shell k ≤ 1) (hρ : 0 < ρ)
    (hr : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let K := D.input (B.state k).1 (B.state k).2
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k
    let s := infraredScale T.native.shell k
    let a : CoefficientRgFiniteSource {e} := fun _ => 1
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      (T.sourceField (E := {e})) k
    let U := B.sourcePrepared k [e]
    let W := sourceRGRawOneSource δ a
    let mass (Y : Raw) := Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖Y z.1 z.2.1 z.2.2‖
    (sourceRGActionSetoid T.native k).r K V →
    K.FiniteAt κ ρ s → (c₁ / cΓ) * (K.normAt κ ρ s).toReal ≤ 1 / 2 →
    V.FiniteAt κ ρ s → (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2 →
    mass U → mass W →
    (∀ n, 2 ≤ n → Even n → ∀ φ : JetLowFamily Real.pi n,
      (∀ l b, ∀ᵐ q ∂(φ l b).spectralMeasure, q ∈ jetAdaptedLowRegion T.native k) →
      (∑ α, ∑' z, U n α z * ∏ l, φ.jetValue l (α l) (z l)) =
        ∑ α, ∑' z, W n α z * ∏ l, φ.jetValue l (α l) (z l)) →
    (∀ n α z, DifferentiableAt ℂ (fun t : ℂ => δ (t • a) n α z) 0) →
    CoefficientRgPhysicalSourceContractedDerivative T.native T.shells T.prescription
      T.compensated T.sourceField a k →
    B.source (k+1) e i j = (1 + (B.history (k+1)).2)⁻¹ * B.bilinearRead k e i j := by
  intro B D K V s a δ U W mass hA hK hk hV hv hU hW hp hd hc
  have hz : 1 + (B.history (k+1)).2 = T.prescription.normalization k := by
    change 1 + KernelChart.z (B.state (k+1)).1 = _
    rw [(p8YPhysical_state_of_isMatched T hT (k+1)).1,
      T.nativeState_ratio_eq hT (k+1), T.prescription_normalization_eq]
  have hsrc : B.source (k+1) e i j = packet8NativeRunYContact T (k+1) e i j :=
    packet8NativeRunY_source_succ T k e i j
  have hleg : (fun l => ((![jetBlackLabel i, jetWhiteLabel j] : Fin 2 → Fin 4) l,
      JetMultiIndex.zero)) = ![(jetBlackLabel i, JetMultiIndex.zero),
        (jetWhiteLabel j, JetMultiIndex.zero)] := by funext l; fin_cases l <;> rfl
  have hg : B.paired k = sourceRGPairing T.native T.shells k :=
    (p8YPhysical_state_of_isMatched T hT k).2
  have hread := q8Marked_of_pair T.native T.shells k H hs hρ hr K V U W i j
    hA hK hk hV hv hU hW hp
  have hdiff := sourceRGSourceFieldDifference_oneSource_succ_of_contractedDerivative
    T.native T.shells T.prescription T.compensated T.sourceField a k hd hc
  rw [hsrc, hz, Item5PrimitivePrefix.bilinearRead, item5_bilinearSymbol_zero,
    hleg, orderedField_singleton_eq_carry_add_marked, hg]
  let g := sourceRGPairing T.native T.shells k
  let R := sourceRGRawAdd U (sourceRGRawMarkedContraction g K.value U)
  change sourceRGRawBilinearReadout (sourceRGRawOneSource
    (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField (k+1)) a) i j = (T.prescription.normalization k)⁻¹ * _
  rw [hdiff]
  have ht := sourceRGRawBilinearReadout_translate R (anchor e) i j
  refine Eq.trans ?_ (congrArg ((T.prescription.normalization k)⁻¹ * ·)
    (ht.trans hread).symm)
  simp only [sourceRGRawBilinearReadout, sourceRGRawNormalize, Nat.reduceDiv,
    pow_one, tsum_mul_left]
  rfl

open Classical

theorem q8Arity_of_allocations (hT : T.IsMatched) (k : ℕ)
    {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (hn : HasSum (fun u => coefficientRgSourceTupleReadout (p180NativeTerm T (k+1) u) e)
      (T.signedScalarReadout (k+1) e)) (V : SourceWord → Raw) (r : ℕ) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let g := sourceRGPairing T.native T.shells (k+1)
    let U := B.sourcePrepared (k+1)
    let l := List.ofFn e
    let O := Fin l.length → Fin (r+1)
    let S := (Finset.univ : Finset (Finset (Fin (r+1)))).filter Finset.Nonempty
    let J (c : SourceRGVacuumColorDatum (r+1)) :=
      JetKernelOneStepWickHistories c.family.blackVertex c.family.whiteVertex
    let R (c : SourceRGVacuumColorDatum (r+1)) (o : O) (a : BulkVacuumOccurrences c × J c) :=
      bulkVacuumBBFRow g V l ⟨r,c,o,a.1,a.2⟩
    (∀ c o, Summable (fun a => ‖R c o a‖)) →
    (∀ c (o : O), sourceRGVacuumContraction g (r+1) c (fun i => U (subword l o i)) =
      sourceRGVacuumContraction g (r+1) c (fun i => V (subword l o i))) →
    (∀ c (M : S) z, coefficientRgSourceTupleReadout (p180NativeTerm T (k+1) ⟨r,c,M,z⟩) e =
      ∑ o ∈ Finset.univ.filter (fun o : O => ∀ i, i ∈ M.val ↔ ∃ t, o t = i),
        ∑ h : J c, R c o (z,h)) →
    HasSum (fun c : SourceRGVacuumColorDatum (r+1) =>
        connectedScalarRoot (B.paired (k+1)) U l ⟨r,c⟩)
      (∑' u, coefficientRgSourceTupleReadout (p180NativeTerm T (k+1) ⟨r,u⟩) e) := by
  intro B g U l O S J R hm hslot hTaylor
  have hg : B.paired (k+1) = g := (p8YPhysical_state_of_isMatched T hT (k+1)).2
  have he : l ≠ [] := by
    intro h
    simpa [l] using congrArg List.length h
  rw [hg]
  have hr := hn.summable.sigma_factor r
  refine (hr.hasSum.sigma (fun c => (hr.sigma_factor c).hasSum)).congr_fun ?_
  intro c
  exact q8Root_of_allocations g U V l he c _ (hr.sigma_factor c)
    (hm c) (hslot c) (hTaylor c)

theorem q8Symbol_of_restore {D : KernelChart} (B : Item5PrimitivePrefix D)
    (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2) (q : Fin 2 → ℝ × ℝ) :
    let ζ := 1 + (B.history (k+1)).2
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
    let W := orderedField (B.paired k) (B.sourcePrepared k) [e]
    let R := bilinear e (D.sourceR (k+1) e W) α
    (∀ m, Summable (fun x => R m x * jetSymbolPhase α q x)) →
    sourceBilinearSymbol α R q =
      sourceBilinearSymbol α (bilinear e W α) q - B.bilinearRead k e i j →
    B.source (k+1) e i j = ζ⁻¹ * B.bilinearRead k e i j →
    sourceBilinearSymbol α (bilinear e (B.sourcePrepared (k+1) [e]) α) q =
      ζ⁻¹ * sourceBilinearSymbol α (bilinear e W α) q := by
  intro ζ α W R hs hf hr
  dsimp only [ζ] at hr
  rw [B.routeB_singleton_symbol_of_f54 k e i j q hs hf, hr, sub_self, add_zero]

theorem q8NoRestore_of_zero {D : KernelChart} (B : Item5PrimitivePrefix D)
    (e : CoefficientRgEdge) (i : Fin 2)
    (hz : ∀ l, l ≠ [] → B.sourcePrepared 0 l = 0) (hc : B.source 1 e i i ≠ 0) :
    B.source 1 e i i ≠ (1 + (B.history 1).2)⁻¹ * B.bilinearRead 0 e i i := by
  have h := orderedField_eq_zero_of_positive (B.paired 0) (B.sourcePrepared 0) [e]
    (by simp) hz
  simpa only [Item5PrimitivePrefix.bilinearRead, item5_bilinearSymbol_zero, h,
    Pi.zero_apply, tsum_zero, mul_zero] using hc

theorem q8Slot_of_analytic (k : ℕ) (l : SourceWord)
    {E : Finset CoefficientRgEdge} (hl : ∀ u ∈ l, u ∈ E)
    (v : CoefficientRgEdge → CoefficientRgFiniteSource E)
    (hv : ∀ u : E, v u = Pi.single u (1 : ℂ))
    {r : ℕ} (M : Finset (Fin r)) (o : Fin l.length → Fin r)
    (ho : ∀ i, i ∈ M ↔ ∃ t, o t = i)
    (i : Fin r) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) (P : Prop) :
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      (T.sourceField (E := E)) k
    let K := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k
    let w := subword l o i
    AnalyticAt ℂ (fun A => δ A n α x) 0 →
    sourceDirectionalDerivative (sourceAllocatedDirections o (v ∘ l.get) i)
      (fun A => if P then (if i ∈ M then δ A else K.value) n α x else 0) 0 =
        (w.length.factorial : ℂ) * (if P then T.signedLatticeReadout k n α x w.get else 0) := by
  intro δ K w ha
  rw [vacuumPlanarSpatial_allocatedDirections_eq_map]
  by_cases hi : i ∈ M
  · have hw : w ≠ [] := by
      obtain ⟨t, ht⟩ := (ho i).mp hi
      change subword l o i ≠ []
      rw [← ht]
      exact Item5PrimitivePrefix.subword_ownerAt_ne_nil l o t
    have hpos : 0 < w.length := List.length_pos_iff.mpr hw
    by_cases hP : P
    · let u (t : Fin w.length) : E := ⟨w.get t,
        hl _ ((item5_subword_sublist l o i).subset (List.get_mem w t))⟩
      let G (I : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource I) :=
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField k A n α x
      have hres {I : Finset CoefficientRgEdge} (h : I ⊆ E) A :
          G E (coefficientRgSourceExtend h A) = G I A :=
        congrArg (fun Y : Raw => Y n α x)
          (sourceRGSourceFieldDifference_comp T.native T.shells T.prescription T.compensated
            _ _ (coefficientRgSourceExtend h) (T.sourceField_extend h) k A)
      have hread : T.signedLatticeReadout k n α x w.get =
          coefficientRgSourceTaylorReadout (G E) u :=
        (T.signedLatticeReadout_eq_fieldDifference k n α x hpos w.get).trans
          (Packet8NativeTrajectoryAt.tupleReadout_eq_taylorReadout_of_analytic_restriction
            G (E := E) ha hres u)
      have hdir : w.map v = List.ofFn (fun t => Pi.single (u t) (1 : ℂ)) := by
        have h : v ∘ w.get = fun t => Pi.single (u t) (1 : ℂ) :=
          funext fun t => hv (u t)
        rw [← h]
        exact (List.ofFn_getElem_eq_map w v).symm
      simp only [hP, hi, ite_true, hread]
      change sourceDirectionalDerivative (w.map v) (G E) 0 = _
      rw [hdir, sourceDirectionalDerivative_ofFn (show AnalyticAt ℂ (G E) 0 from ha),
        coefficientRgSourceTaylorReadout, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
    · have hn : w.map v ≠ [] := by simpa using hw
      simp only [hP, ite_false, mul_zero]
      exact congrFun (sourceDirectionalDerivative_const_of_ne_nil (w.map v) hn 0) 0
  · have hw : subword l o i = [] := subword_eq_nil_of_not_assigned l o i (fun h =>
      hi ((ho i).mpr (by simpa using h)))
    have hzero : T.signedLatticeReadout k n α x w.get = K.value n α x :=
      (congrArg (fun t : SourceWord => T.signedLatticeReadout k n α x t.get) hw).trans
        (T.signedLatticeReadout_zero_order k n α x ([] : SourceWord).get)
    rw [hzero]
    simp only [w, hw, List.map_nil, sourceDirectionalDerivative, hi, ite_false,
      List.length_nil, Nat.factorial_zero, Nat.cast_one, one_mul]

open Lozenge Transfer in
theorem q8Taylor_of_analytic (k : ℕ) (l : SourceWord)
    (ha : ∀ (I : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ
      (fun A : CoefficientRgFiniteSource I => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField k A n α x) 0)
    {r : ℕ} (c : SourceRGVacuumColorDatum (r+1))
    (M : (Finset.univ : Finset (Finset (Fin (r+1)))).filter Finset.Nonempty)
    (z : BulkVacuumOccurrences c) :
    let V : SourceWord → Raw := fun w n a x => T.signedLatticeReadout k n a x w.get
    let g := sourceRGPairing T.native T.shells k
    let J := JetKernelOneStepWickHistories c.family.blackVertex c.family.whiteVertex
    coefficientRgSourceTupleReadout (p180NativeTerm T k ⟨r,c,M,z⟩) l.get =
      ∑ o ∈ Finset.univ.filter (fun o : Fin l.length → Fin (r+1) =>
        ∀ i, i ∈ M.val ↔ ∃ t, o t = i), ∑ h : J, bulkVacuumBBFRow g V l ⟨r,c,o,z,h⟩ := by
  intro V g J
  let E := coefficientRgSourceTupleSupport l.get
  let e (t : Fin l.length) : E := ⟨l.get t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
  let v (u : CoefficientRgEdge) : CoefficientRgFiniteSource E :=
    if h : u ∈ E then Pi.single (⟨u,h⟩ : E) 1 else 0
  have hv (u : E) : v u = Pi.single u 1 := by simp [v, u.property]
  have hl : ∀ u ∈ l, u ∈ E := by
    intro u hu
    obtain ⟨t, ht⟩ := List.mem_iff_get.mp hu
    rw [← ht]
    exact (e t).property
  have hv' : (fun t => Pi.single (e t) (1 : ℂ)) = v ∘ l.get :=
    funext fun t => (hv (e t)).symm
  let y := jetKernelOneStepOccurrences z (fun i => (Fin.cast c.vacuum i).elim0)
    (fun i => (Fin.cast c.vacuum i).elim0)
  let C := jetKernelOneStepCovariance g.value z
  let B := ∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
    ∑ h ∈ compatibleContractionHistories S.toList c.family.blackVertex c.family.whiteVertex,
      renormalizedVertexBBFChannel c.family C S h
  have hB : (∑ h : J, renormalizedVertexBBFChannel c.family C h.1.val h.2.val) = B :=
    sum_subtype_histories wickSpanningTrees
      (fun S => compatibleContractionHistories S.toList c.family.blackVertex c.family.whiteVertex)
      (renormalizedVertexBBFChannel c.family C)
  refine (sourceRGRunningVacuumTerm_taylorReadout_eq_sourceAllocations T.native T.shells
    T.prescription T.compensated T.sourceField (T.sourceField_zero E) k ⟨r,c,M,z⟩ e (ha E)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr
  · exact Finset.filter_congr_decidable _ _ _
  intro o ho
  let K (i : Fin (r+1)) := V (subword l o i)
  let P := jetKernelOneStepInputProduct c.family (sourceRGRawMaskedInput c.family c.mask K) y
  let A := ∏ i, ((subword l o i).length.factorial : ℂ)
  let D := jetKernelOneStepDatumNormalization c.family
  have hrow : (∑ h : J, bulkVacuumBBFRow g V l ⟨r,c,o,z,h⟩) =
      (((r+1).factorial : ℂ)⁻¹ * (l.length.factorial : ℂ)⁻¹ * A) * D * (P * B) := by
    rw [← hB, Finset.mul_sum, Finset.mul_sum]
    rfl
  rw [hrow, show (((r+1).factorial : ℂ)⁻¹ * (l.length.factorial : ℂ)⁻¹ * A) * D * (P * B) =
    (l.length.factorial : ℂ)⁻¹ * (((r+1).factorial : ℂ)⁻¹ * (D * B)) * (A * P) by ring]
  apply congrArg ((l.length.factorial : ℂ)⁻¹ * (((r+1).factorial : ℂ)⁻¹ * (D * B)) * ·)
  unfold A P jetKernelOneStepInputProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [hv']
  let a (j : Fin (c.family.words i).length) := (y ((c.family.words i).get j)).1
  let x (j : Fin (c.family.words i).length) := (y ((c.family.words i).get j)).2
  exact q8Slot_of_analytic T k l hl v hv M.val o (Finset.mem_filter.mp ho).2 i _ a x
    (c.mask i a) (ha E _ a x)

theorem q8Arity_of_slots (hT : T.IsMatched) (k : ℕ)
    {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (hn : HasSum (fun u => coefficientRgSourceTupleReadout (p180NativeTerm T (k+1) u) e)
      (T.signedScalarReadout (k+1) e))
    (ha : ∀ (I : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ
      (fun A : CoefficientRgFiniteSource I => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField (k+1) A n α x) 0) (r : ℕ) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let g := sourceRGPairing T.native T.shells (k+1)
    let U := B.sourcePrepared (k+1)
    let V : SourceWord → Raw := fun w n a x => T.signedLatticeReadout (k+1) n a x w.get
    let l := List.ofFn e
    let O := Fin l.length → Fin (r+1)
    (∀ (c : SourceRGVacuumColorDatum (r+1)) (o : O), Summable (fun a : BulkVacuumOccurrences c ×
      JetKernelOneStepWickHistories c.family.blackVertex c.family.whiteVertex =>
      ‖bulkVacuumBBFRow g V l ⟨r,c,o,a⟩‖)) →
    (∀ c (o : O), sourceRGVacuumContraction g (r+1) c (fun i => U (subword l o i)) =
      sourceRGVacuumContraction g (r+1) c (fun i => V (subword l o i))) →
    HasSum (fun c : SourceRGVacuumColorDatum (r+1) =>
        connectedScalarRoot (B.paired (k+1)) U l ⟨r,c⟩)
      (∑' u, coefficientRgSourceTupleReadout (p180NativeTerm T (k+1) ⟨r,u⟩) e) := by
  intro B g U V l O hm hslot
  refine q8Arity_of_allocations T hT k e hn V r hm hslot ?_
  intro c M z
  have hl : l.length = m+1 := List.length_ofFn
  have he : l.get = e ∘ Fin.cast hl := funext (List.get_ofFn e)
  have h := q8Taylor_of_analytic T (k+1) l ha c M z
  rw [he, sourceTupleReadout_cast _ hl.symm] at h
  exact h

/-! The induction invariant records adapted tests at every positive source
length and every positive even field degree. It intentionally does not assert
pointwise equality of the raw prepared table. -/

def P8YFullAdaptedPairingAt (j : ℕ) : Prop :=
  let P := (packet8NativeRunYPhysical T).toPrimitive
  ∀ {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge)
    {n : ℕ} (hn : 2 ≤ n) (he : Even n)
    (mask : (Fin n → JetLeg) → Prop) [DecidablePred mask]
    (φ : JetLowFamily Real.pi n),
    (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native j) →
    (∑ α : Fin n → JetLeg, ∑' x,
      (if mask α then P.sourcePrepared j (List.ofFn e) n α x else 0) *
        ∏ l, φ.jetValue l (α l) (x l)) =
    ∑ α : Fin n → JetLeg, ∑' x,
      T.runningVacuumChild j mask α x e * ∏ l, φ.jetValue l (α l) (x l)

def P8YInductionInvariantAt (j : ℕ) (κ ρ : ℝ) : Prop :=
  P8YPrefix T j ∧
  (∀ {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge),
    let P := (packet8NativeRunYPhysical T).toPrimitive
    let U : Raw := P.sourcePrepared j (List.ofFn e)
    let V : Raw := fun n α x => T.signedLatticeReadout j n α x e
    let s := infraredScale T.native.shell j
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) ∧
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖V z.1 z.2.1 z.2.2‖)) ∧
  P8YFullAdaptedPairingAt T j

/-! The fixed-allocation comparison is kept separate from the tested
invariant. This is the occurrence-family replacement still needed to advance
the invariant through a general source word. -/

def P8YSlotReplacementAt (j : ℕ) : Prop :=
  let B := (packet8NativeRunYPhysical T).toPrimitive
  let g := sourceRGPairing T.native T.shells j
  let U := B.sourcePrepared j
  let V : SourceWord → Raw := fun e n α x => T.signedLatticeReadout j n α x e.get
  ∀ {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (r : ℕ),
    let l := List.ofFn e
    let O := Fin l.length → Fin (r+1)
    ∀ (c : SourceRGVacuumColorDatum (r+1))
      (o : O),
      sourceRGVacuumContraction g (r+1) c
        (fun i => U (subword l o i)) =
      sourceRGVacuumContraction g (r+1) c
        (fun i => V (subword l o i))

def P8YArityAt (j : ℕ) : Prop :=
  let B := (packet8NativeRunYPhysical T).toPrimitive
  ∀ {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (r : ℕ),
    HasSum (fun c : SourceRGVacuumColorDatum (r+1) =>
      connectedScalarRoot (B.paired j) (B.sourcePrepared j) (List.ofFn e) ⟨r,c⟩)
      (∑' u, coefficientRgSourceTupleReadout (p180NativeTerm T j ⟨r,u⟩) e)

def P8YAllocationRowsSummableAt (j : ℕ) : Prop :=
  let g := sourceRGPairing T.native T.shells j
  ∀ {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (r : ℕ),
    let V : SourceWord → Raw := fun word n α x => T.signedLatticeReadout j n α x word.get
    let l := List.ofFn e
    let O := Fin l.length → Fin (r+1)
    let J (c : SourceRGVacuumColorDatum (r+1)) :=
      JetKernelOneStepWickHistories c.family.blackVertex c.family.whiteVertex
    ∀ (c : SourceRGVacuumColorDatum (r+1)) (o : O),
      Summable (fun a : BulkVacuumOccurrences c × J c =>
        ‖bulkVacuumBBFRow g V l ⟨r,c,o,a.1,a.2⟩‖)

def P8YInductionSuccessorAt (j : ℕ) (κ ρ : ℝ) : Prop :=
  P8YInductionInvariantAt T j κ ρ →
    P8YInductionInvariantAt T (j+1) κ ρ ∧ P8YSlotReplacementAt (T := T) (j+1)

/-- The strengthened tested invariant advances by ordinary induction; each
successor also records the signed slot replacement at that depth. -/
theorem p8YInvariant_allDepth_of_successor {κ ρ : ℝ}
    (hzero : P8YInductionInvariantAt T 0 κ ρ)
    (hstep : ∀ j, P8YInductionSuccessorAt T j κ ρ) :
    ∀ j, P8YInductionInvariantAt T j κ ρ ∧
      (j = 0 ∨ P8YSlotReplacementAt (T := T) j) := by
  intro j
  induction j with
  | zero => exact ⟨hzero, Or.inl rfl⟩
  | succ j ih =>
      obtain ⟨hnext, hslot⟩ := hstep j ih.1
      exact ⟨hnext, Or.inr hslot⟩

/-- Full adapted pairings provide the analytic input for Taylor allocation;
the remaining row and slot bounds then yield the fixed-depth arity comparison. -/
theorem p8YArityAt_of_invariant_and_slots (hT : T.IsMatched) (j : ℕ)
    {κ ρ : ℝ} (hI : P8YInductionInvariantAt T (j+1) κ ρ)
    (hrows : ∀ {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge),
      HasSum (fun u => coefficientRgSourceTupleReadout
        (p180NativeTerm T (j+1) u) e) (T.signedScalarReadout (j+1) e))
    (hmass : P8YAllocationRowsSummableAt (T := T) (j+1))
    (hslot : P8YSlotReplacementAt (T := T) (j+1)) :
    P8YArityAt T (j+1) := by
  intro m e r
  rcases hI.1 with ⟨_, _, hInput, _, _⟩
  have ha : ∀ E n α x, AnalyticAt ℂ
      (fun A : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField (j+1) A n α x) 0 := by
    intro E n α x
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated (j+1)
    have hEq :
        (fun A : CoefficientRgFiniteSource E =>
          sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
            T.sourceField (j+1) A n α x) =
        (fun A => T.runningSourceInput (j+1) E A n α x - U.value n α x) := by
      funext A
      simp [Packet8NativeTrajectoryAt.runningSourceInput, U, sourceRGRawAdd]
    rw [hEq]
    exact (hInput E n α x).sub analyticAt_const
  let V : SourceWord → Raw := fun word n α x =>
    T.signedLatticeReadout (j+1) n α x word.get
  have hm : ∀ (c : SourceRGVacuumColorDatum (r+1))
      (o : Fin (List.ofFn e).length → Fin (r+1)),
      Summable (fun a : BulkVacuumOccurrences c ×
        JetKernelOneStepWickHistories c.family.blackVertex c.family.whiteVertex =>
        ‖bulkVacuumBBFRow (sourceRGPairing T.native T.shells (j+1)) V
          (List.ofFn e) ⟨r,c,o,a.1,a.2⟩‖) := by
    simpa only [P8YAllocationRowsSummableAt] using hmass e r
  have hs : ∀ (c : SourceRGVacuumColorDatum (r+1))
      (o : Fin (List.ofFn e).length → Fin (r+1)),
      sourceRGVacuumContraction (sourceRGPairing T.native T.shells (j+1))
        (r+1) c
        (fun i => (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared
          (j+1) (subword (List.ofFn e) o i)) =
      sourceRGVacuumContraction (sourceRGPairing T.native T.shells (j+1))
        (r+1) c (fun i => V (subword (List.ofFn e) o i)) := by
    simpa only [P8YSlotReplacementAt] using hslot e r
  exact q8Arity_of_slots T hT j e (hrows e) ha r hm hs

/-- Assemble every positive-depth arity comparison from the strengthened
successor invariant, allocation-row mass, and the native Taylor readouts. -/
theorem p8YArity_allDepth_of_invariantSuccessor (hT : T.IsMatched)
    {κ ρ : ℝ} (hzero : P8YInductionInvariantAt T 0 κ ρ)
    (hstep : ∀ j, P8YInductionInvariantAt T j κ ρ →
      P8YInductionInvariantAt T (j+1) κ ρ ∧ P8YSlotReplacementAt (T := T) (j+1))
    (hrows : ∀ j, P8YAllocationRowsSummableAt (T := T) (j+1))
    (hTaylor : ∀ j {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge),
      HasSum (fun u => coefficientRgSourceTupleReadout
        (p180NativeTerm T (j+1) u) e) (T.signedScalarReadout (j+1) e)) :
    ∀ j, P8YArityAt T (j+1) := by
  have hAll := p8YInvariant_allDepth_of_successor (T := T) hzero hstep
  intro j
  have hInvariant := hAll (j+1)
  have hSlot : P8YSlotReplacementAt (T := T) (j+1) := by
    rcases hInvariant.2 with hBase | hSlot
    · omega
    · exact hSlot
  have hAt : P8YArityAt T (j+1) :=
    p8YArityAt_of_invariant_and_slots T hT j hInvariant.1
    (hTaylor j) (hrows j) hSlot
  change ∀ {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (r : ℕ),
    HasSum (fun c : SourceRGVacuumColorDatum (r+1) =>
      connectedScalarRoot ((packet8NativeRunYPhysical T).toPrimitive.paired (j+1))
        ((packet8NativeRunYPhysical T).toPrimitive.sourcePrepared (j+1))
        (List.ofFn e) ⟨r,c⟩)
      (∑' u, coefficientRgSourceTupleReadout
        (p180NativeTerm T (j+1) ⟨r,u⟩) e)
  intro m e r
  exact @hAt m e r

/-- At one source label, the native positive-order child is the raw
directional derivative used by the physical restore identity. -/
theorem q8RunningVacuumChild_eq_oneSource (j n : ℕ) (e : CoefficientRgEdge)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (hAnalytic : ∀ E n α x, AnalyticAt ℂ
      (fun A : CoefficientRgFiniteSource E => T.runningSourceInput j E A n α x) 0) :
    T.runningVacuumChild j (fun _ => True) α x ![e] =
      sourceRGRawOneSource
        (fun A : CoefficientRgFiniteSource {e} =>
          sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
            T.sourceField j A)
        (fun _ => 1) n α x := by
  have hchild := T.runningVacuumChild_eq_maskedInput j (fun _ => True) α x ![e] hAnalytic
  have hread := T.signedLatticeReadout_eq_fieldDifference j n α x (by decide : 0 < 1) ![e]
  let G (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :=
    sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField j A n α x
  let E : Finset CoefficientRgEdge := {e}
  let u : Fin 1 → E := fun _ => ⟨e, Finset.mem_singleton_self e⟩
  let a : CoefficientRgFiniteSource E := fun _ => 1
  have hG : AnalyticAt ℂ (G E) 0 := by
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    have hEq : G E = fun A => T.runningSourceInput j E A n α x - U.value n α x := by
      funext A
      simp [G, Packet8NativeTrajectoryAt.runningSourceInput, U, sourceRGRawAdd]
    rw [hEq]
    exact (hAnalytic E n α x).sub analyticAt_const
  have hres {I : Finset CoefficientRgEdge} (h : I ⊆ E) A : G E
      (coefficientRgSourceExtend h A) = G I A :=
    congrArg (fun Y : SourceRGRawKernel => Y n α x)
      (sourceRGSourceFieldDifference_comp T.native T.shells T.prescription T.compensated
        _ _ (coefficientRgSourceExtend h) (T.sourceField_extend h) j A)
  have hTuple := Packet8NativeTrajectoryAt.tupleReadout_eq_taylorReadout_of_analytic_restriction
    G hG hres u
  have hu : Subtype.val ∘ u = ![e] := by
    funext i
    fin_cases i
    rfl
  rw [hu] at hTuple
  have hBasis : a = Pi.single (u 0) (1 : ℂ) := by
    funext v
    have hv : v = u 0 := Subtype.ext (Finset.mem_singleton.mp v.property)
    subst v
    simp [a, u]
  have hLinear : HasDerivAt (fun t : ℂ => t • a) a 0 := by
    simpa using (hasDerivAt_id' (x := (0 : ℂ))).smul_const a
  have hChain : HasDerivAt (fun t : ℂ => G E (t • a))
      (fderiv ℂ (G E) 0 a) 0 :=
    hG.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLinear
      (zero_smul _ _).symm
  have hTaylor : coefficientRgSourceTaylorReadout (G E) u =
      deriv (fun t : ℂ => G E (t • a)) 0 := by
    unfold coefficientRgSourceTaylorReadout
    change ((Nat.factorial 1 : ℂ)⁻¹) *
      iteratedFDeriv ℂ 1 (G E) 0 (fun _ => Pi.single (u 0) (1 : ℂ)) = _
    rw [← hBasis]
    simpa only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      iteratedFDeriv_one_apply] using hChain.deriv.symm
  calc
    T.runningVacuumChild j (fun _ => True) α x ![e] =
        T.signedLatticeReadout j n α x ![e] := by
      rw [hchild]
      simp only [if_pos]
      rfl
    _ = coefficientRgSourceTupleReadout
        (fun F => G F) ![e] := hread
    _ = coefficientRgSourceTaylorReadout (G E) u := hTuple
    _ = deriv (fun t : ℂ => G E (t • a)) 0 := hTaylor
    _ = sourceRGRawOneSource
        (fun A : CoefficientRgFiniteSource {e} =>
          sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
            T.sourceField j A) (fun _ => 1) n α x := rfl

/-- The singleton restore follows from the strengthened incoming invariant
once the ordinary finite-disc bounds and contracted derivative are supplied. -/
theorem q8YRestore_of_invariant (hT : T.IsMatched) (k : ℕ) (e : CoefficientRgEdge)
    (i j : Fin 2) {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native k κ c₁ cΓ (T.shells k))
    (hs : infraredScale T.native.shell k ≤ 1) (hρ : 0 < ρ)
    (hr : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hI : P8YInductionInvariantAt T k κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      let K := D.input (B.state k).1 (B.state k).2
      let s := infraredScale T.native.shell k
      K.FiniteAt κ ρ s)
    (hk : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      let K := D.input (B.state k).1 (B.state k).2
      let s := infraredScale T.native.shell k
      (c₁ / cΓ) * (K.normAt κ ρ s).toReal ≤ 1 / 2)
    (hV : let s := infraredScale T.native.shell k
      let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k
      V.FiniteAt κ ρ s)
    (hv : let s := infraredScale T.native.shell k
      let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k
      (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (hd : ∀ n α z, let a : CoefficientRgFiniteSource {e} := fun _ => 1
      let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        (T.sourceField (E := {e})) k
      DifferentiableAt ℂ (fun t : ℂ => δ (t • a) n α z) 0)
    (hc : CoefficientRgPhysicalSourceContractedDerivative T.native T.shells
      T.prescription T.compensated (T.sourceField (E := {e})) (fun _ => 1) k) :
    (packet8NativeRunYPhysical T).toPrimitive.source (k+1) e i j =
      (1 + ((packet8NativeRunYPhysical T).toPrimitive.history (k+1)).2)⁻¹ *
        (packet8NativeRunYPhysical T).toPrimitive.bilinearRead k e i j := by
  let B := (packet8NativeRunYPhysical T).toPrimitive
  let D := physicalKernelChart (movingNativeChart T.outer) false
  let K := D.input (B.state k).1 (B.state k).2
  let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k
  let s := infraredScale T.native.shell k
  let a : CoefficientRgFiniteSource {e} := fun _ => 1
  let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
    (T.sourceField (E := {e})) k
  let U := B.sourcePrepared k [e]
  let W := sourceRGRawOneSource δ a
  let mass (Y : Raw) := Summable fun z : HmsosSampledSourceCoefficient =>
    hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖Y z.1 z.2.1 z.2.2‖
  rcases hI.1 with ⟨hAction, _, hInput, _, _⟩
  have hMass := hI.2.1 (m := 1) (by omega) ![e]
  have hChild : ∀ n α z, T.runningVacuumChild k (fun _ => True) α z ![e] =
      W n α z := by
    intro n α z
    exact q8RunningVacuumChild_eq_oneSource T k n e α z hInput
  have hWV : W = fun n α z => T.signedLatticeReadout k n α z ![e] := by
    funext n α z
    have h := hChild n α z
    have hread : T.runningVacuumChild k (fun _ => True) α z ![e] =
        T.signedLatticeReadout k n α z ![e] := by
      rw [T.runningVacuumChild_eq_maskedInput k (fun _ => True) α z ![e] hInput]
      simp only [if_true, Packet8NativeTrajectoryAt.signedLatticeReadout]
    exact h.symm.trans hread
  have hW : mass W := by
    rw [hWV]
    exact hMass.2
  have hpair : ∀ n, 2 ≤ n → Even n → ∀ φ : JetLowFamily Real.pi n,
      (∀ l b, ∀ᵐ q ∂(φ l b).spectralMeasure, q ∈ jetAdaptedLowRegion T.native k) →
      (∑ α, ∑' z, U n α z * ∏ l, φ.jetValue l (α l) (z l)) =
        ∑ α, ∑' z, W n α z * ∏ l, φ.jetValue l (α l) (z l) := by
    intro n hn he φ hsupport
    have h := hI.2.2 (by omega : 0 < 1) ![e] hn he (fun _ => True) φ hsupport
    have hlist : List.ofFn ![e] = [e] := rfl
    simpa only [U, B, hlist, if_true, hChild] using h
  exact q8YRestore_of_pair T hT k e i j H hs hρ hr hAction hK hk hV hv
    hMass.1 hW hpair hd hc

end TiltedIsing.Impl.RG

end
