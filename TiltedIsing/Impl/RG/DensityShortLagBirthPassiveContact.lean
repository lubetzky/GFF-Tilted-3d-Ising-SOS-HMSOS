-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthMatrix
public import TiltedIsing.Impl.Reference.NativeCenteredProbeLimit

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- For a passive marked label the centered torus mass controls the full
Taylor contact. A vanishing centered mass therefore forces its signed
plane contact limit to vanish. -/
theorem shortLag_passiveTaylorContact_eq_zero_of_centeredMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (U : ℝ → NativePositionWords labels)
    (x : ∀ L, Alg (irDim (packet7InitialRadius D) L))
    (κ ρ : ℝ) (hρ : 0 < ρ) (b : NativePositionLocalLabel 1) (v : ℂ)
    (hb : b ≠ nativePositionLocalPairColors (decide (w = 1))) :
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    let T (L : {L : ℝ // 0 < L}) := (packet7InitialRadius D/2)*L.val
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let l := comap Subtype.val atTop (α := {L : ℝ // 0 < L})
    let α (L : {L : ℝ // 0 < L}) :=
      haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
      haveI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
        (nativePositionTrimGeometryT (T L) R hR) (nativeDivisor D g j)
        (nativeDivisor D g (j+1)) (U L.val) 1 b
    let contactMass (L : {L : ℝ // 0 < L}) :=
      haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
      haveI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
      haveI : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR) Fact.out⟩
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionColumnRowsT labels D g w j L.val (U L.val) (x L.val)
      ∑' a : NativePositionLocalLabel 1,
        nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 (.contact a)) (rows 1 (.contact a))
    Tendsto α l (𝓝 v) → Tendsto contactMass l (𝓝 0) → v = 0 := by
  intro R T hR l α contactMass hα hMass
  have hUpper : Tendsto (fun L => ENNReal.ofReal ((ρ^2)⁻¹) * contactMass L) l (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hMass (Or.inr ENNReal.ofReal_ne_top :
        (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal ((ρ^2)⁻¹) ≠ ⊤)
  have hZero : Tendsto α l (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun L => ?_)
    let : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
    let : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
    let : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR) Fact.out⟩
    have hRow := nativePositionColumnRowsT_contact labels D g w j L.val (U L.val) (x L.val) b
    have hSub : nativePositionColumnContactSubtraction D g w j L.val (x L.val) 1 b = 0 :=
      ite_eq_right hb
    have hRow' : nativePositionColumnRowsT labels D g w j L.val (U L.val) (x L.val)
        1 (.contact b) = VectorMeasure.dirac 0 (α L) := by
      simpa only [hSub, sub_zero] using hRow
    have hAtom : ENNReal.ofReal (ρ^2) * ‖α L‖ₑ ≤ contactMass L := by
      dsimp only [contactMass]
      refine le_trans ?_ (ENNReal.le_tsum b)
      rw [hRow']
      exact (nativeJetMass_markedPairAtom (T L) κ ρ (R/2) (R/2) (half_pos hR) (α L)).ge
    calc
      ‖α L‖ₑ = ENNReal.ofReal ((ρ^2)⁻¹) * (ENNReal.ofReal (ρ^2) * ‖α L‖ₑ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hAtom
  let : l.NeBot := Filter.comap_neBot_iff_frequently.mpr <| by
    change ∃ᶠ L : ℝ in atTop, L ∈ Set.range (Subtype.val : {L : ℝ // 0 < L} → ℝ)
    rw [Subtype.range_coe_subtype]
    exact (eventually_gt_atTop (0 : ℝ)).frequently
  exact tendsto_nhds_unique hα hZero

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- A matched marginal with a vanishing passive contact gives the
opposite-flavour diagonal entry of the translated unit insertion. -/
theorem shortLag_unitMatrix_oppositeDiagonal_eq_zero_of_passiveContact
    (A : AdaptedInfraredCutoffData) (B : Item5PrimitivePrefix (physicalKernelChart A false))
    (g : ℂ) (i v : Fin 2) (hvi : v ≠ i) (e : Fin 3) (k n : ℕ) (hk : 0 < k)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) :
    let D := physicalNativeShellChart A
    let j := k+n
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let L := (nativePositionPlaneBirthLabels (decide (w = 1)) k n).2
    let V := nativePositionPlaneBirthTrack D g w k seed n
    let deg := nativePositionMarkedUntrimmedDegree L
    let M := nativePositionMarkedUntrimmedRows L D g j V
    let X := B.withTranslatedDiagonalBirth k e i
    let ζ := 1 + (X.history (j+1)).2
    let U := sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) [(0,e)])
    ζ ≠ 0 →
    ∀ (K J : JetKernel D.shell.p) {κ ρ s : ℝ}, 0 ≤ κ → 0 < ρ → 0 < s →
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
      (∀ f a x, HasSum (fun t : Pt => sourceRGRawNormalize ζ
        (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) f a x)
        (K.value f a x)) →
      K.symbol 1 (jetQuadraticLabels v) 0 =
        ((J.smul (-1)).normalize ζ).symbol 1 (jetQuadraticLabels v) 0 →
      PlaneLeafSymbolInv D deg (nativePositionMarkedUntrimmedColors L)
        (nativePositionMarkedUntrimmedDirections L) (markedPush deg M) j
        (fun m => (packet7C3SeedPhysicalFactor D m : ℂ)) J →
      nativePositionPlaneMarkedTaylorContact L D g j V
        (nativePositionLocalPairColors
          (decide (packet7C3Chirality (referenceLatticeOrientedFlavor D v) = 1))) = 0 →
      B.unitMatrix j k (0,e) (v,v) (i,i) = 0 := by
  intro D j w L V deg M X ζ U hζ K J κ ρ s hκ hρ hs hDisc hMarg hSymbol hInv hContact
  have h := X.zeroTransfer_untrimmed_diagonal_symbol j e v K
    (B.withTranslatedDiagonalBirth_sourcePrepared_covariant k e i j) hκ hρ hs hDisc
    (fun m x => hMarg 2 (fun l => ((jetQuadraticLabels v) l, m l)) x)
  change K.symbol 1 (jetQuadraticLabels v) 0 = ζ⁻¹ * X.bilinearRead j (0,e) v v at h
  have hPlane := shortLag_untrimmedSymbol_diagonal_eq_markedTaylorContact L D g j V J v hInv
  rw [hContact, mul_zero] at hPlane
  rw [hSymbol, JetKernel.symbol_normalize, JetKernel.symbol_smul, hPlane, mul_zero, mul_zero] at h
  have hRead : X.bilinearRead j (0,e) v v = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero hζ)
  have hj₀ : j ≠ 0 := by dsimp [j]; omega
  have hCarry : X.sourceCarry j (0,e) v v = 0 := by
    simp [X, sourceCarry, withTranslatedDiagonalBirth, hj₀, hvi]
  have hUnit := B.withTranslatedDiagonalBirth_bilinearIncrement hk j (0,e) i v v
  change X.bilinearIncrement j (0,e) v v = _ at hUnit
  rw [← hUnit, bilinearIncrement, hRead, hCarry, sub_zero, zero_div]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
