-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredSeedInvariant
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedSeedSupport
public import TiltedIsing.Impl.RG.RouteBReferencePreparedSingletonLaw
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredTranslation
public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferContraction
public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferSuccessor
public import TiltedIsing.Impl.Reference.NativeUVMarkedPlane
import TiltedIsing.Impl.Reference.W4MarkedSeedIdentification
import TiltedIsing.Impl.Reference.NativeUVWordReconstruction
import TiltedIsing.Impl.Reference.NativeRemainderRepresentation
import TiltedIsing.Impl.Reference.UVRestart
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
public import TiltedIsing.Impl.Reference.W4FirstShellRetainedMatching
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedOrdinarySeed
public import TiltedIsing.Impl.RG.RouteBReferenceRetainedProbeSymbol
import all TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
import all TiltedIsing.Impl.Reference.PlaneTerminalFieldFactor
import TiltedIsing.Impl.RG.DensityPlaneProbeContact
public import TiltedIsing.Impl.Reference.RouteBMarkedTupleProbeMass
import all TiltedIsing.Impl.Reference.FreeRun
public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeTupleCumulant
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedReadoutSum
import TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import all TiltedIsing.Impl.Reference.NativeMarkedContactComparison
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # Matched marked input for the restored Route B diagonal -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow.TwoRun

/-- The actual prepared marked seed has a single marginal with both exact
Fourier support and the signed native leaf expansion. These are the two
incoming tests for the unary and positive-order shell contractions. -/
theorem routeBRestoredInitialOrdinaryQuartic_matchedSeed_of_discMass_and_viaUV
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (e : Fin 3) (hb : 0 < b) (hbπ : 2*b < Real.pi)
    {κ ρ σ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hGuard : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let width := packet7InitialRadius D / 2
    let w (χ : Bool) : ℤˣ := if χ then 1 else -1
    let weight (χ : Bool) := -c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
      Weak51.packet9InitialDensity D g (w χ)
    (∀ f hf χ β r, ∀ᵐ x ∂(V f 1 hf χ β r).variation, x (.inl ⟨0, by omega⟩) = 0) →
    (∀ f hf χ β r E, MeasurableSet E → Weak51.FiniteWindow.ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < width * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 M r χ β (.inl ⟨0, by omega⟩) E) (V f 1 hf χ β r E)) →
    (∀ χ, (markedUVRead D (markedUVBare D (w χ))).normAt 0 1 (infraredScale D.shell 0) < ⊤) →
    (∀ χ, (∑' r : ℕ, (markedUVRead D (markedUVOrderMeasures D (w χ)
      ((g : ℂ) / (packet7C3Parameters D).discriminant) r)).normAt 0 1 (infraredScale D.shell 0)) < ⊤) →
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖) →
    ∃ J : JetKernel (physicalKernelChart A false).p,
      J.FiniteAt κ ρ σ ∧ J.ReferenceFlavorNeutral ∧
      J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) ∧
      (∀ n a x, HasSum (fun t : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] n a x)
        (J.value n a x)) ∧
      let I := Bool × MarkedUVPositionIndex 1
      let deg (l : I) := (markedUVPositionLabels D (w l.1)).degree 1 l.2
      let col (l : I) := (markedUVPositionLabels D (w l.1)).colors 1 l.2
      let dirs (l : I) := (markedUVPositionLabels D (w l.1)).directions 1 l.2
      let U (l : I) := (weight l.1 * (nativeDivisor D g 0)⁻¹^(deg l/2)) •
        (markedUVPositionSeed D g (w l.1) 1 l.2).map (fermionRestrict (deg l) 1)
      PlaneLeafSymbolInv D deg col dirs U 0 (fun d => (packet7C3SeedPhysicalFactor D d : ℂ)) J := by
  intro D X width w weight hPin hVia hBare hOrd hDisc
  have hCov := routeBRestoredInitialOrdinaryQuartic_prepared_covariant_of_orderSupport
    A b g c V hfin hV hGuard 0
  have hLaw := routeBRestoredInitialOrdinaryQuartic_sourcePrepared_singleton_law A b g c V hfin 0
  obtain ⟨J, hJ, hRead⟩ := routeB_zeroTransferKernel_exists_of_discMass
    (X.sourcePrepared 0) e hCov hLaw hκ hρ hσ hDisc
  have hNeutral := routeBRestoredInitialOrdinaryQuartic_zeroTransfer_neutral_of_marginal
    A b g c V hfin hV hGuard 0 e J hRead
  exact ⟨J, hJ, hNeutral,
    routeBRestoredInitialOrdinaryQuartic_zeroTransferSeed_exactSupport_of_marginal
      A b g c V hfin hV hGuard hκ hρ hσ hb hbπ e J hJ hPin hRead,
    hRead, routeBRestoredInitialOrdinaryQuartic_markedSeed_leafInvariant_of_viaUV
      A b g c V hfin e hb hbπ hκ hρ hσ J hJ hNeutral hPin hVia hBare hOrd hRead⟩

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Metric PowerSeries TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped Topology

/-- The plane limit of the cutoff-matched positive marked UV words is the
positive-order part of the very seed used in the lattice leaf expansion. -/
theorem routeB_nativeMarkedUVWords_eq_seed_of_massLimit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (F : Ici (1 : ℝ) → (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (V : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    let t := packet7InitialRadius D / 2
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    let q : ℂ := (((t * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ))⁻¹
    let z := g / ((packet7C3Parameters D).discriminant : ℂ)
    let U (L : ℝ) := nativeUVMarkedMeasure z q (F ⟨max 1 (t*L), le_max_left _ _⟩)
    (∀ (L : Ici (1 : ℝ)) f hf β r,
      let hL : 0 < L.val := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      Tendsto (fun M => VectorMeasure.etvDist (F L f hf β r)
        (nativeUVC3TopCoefficient L t hL (packet7C3PositionScale_pos D)
          ⟨1, by norm_num⟩ 0 M r χ β (.inr 0))) atTop (𝓝 0)) →
    Tendsto (fun L => nativeJetFamilyMassAt (fun l : NativeUVMarkedIndex => l.1.val)
      (t*L) κ ρ 1 1 (fun _ _ => []) (U L - V)) atTop (𝓝 0) →
    ∀ l, V l = markedUVPositionSeed D g w 1 (.inr l) := by
  intro t χ q z U hCut hMass l
  have ht : 0 < t := packet7C3PositionScale_pos D
  let p (L : ℝ) : Ici (1 : ℝ) := ⟨max 1 (t*L), le_max_left _ _⟩
  have hp : Tendsto p atTop atTop := tendsto_Ici_atTop.mpr
    (tendsto_atTop_mono (fun L => le_max_right (1 : ℝ) (t*L)) (tendsto_id.const_mul_atTop ht))
  have hSeed := (markedUVOrders_tendsto_of_fixedPeriodCutoffLimits D w l.1.val l.1.property.1
    l.2.2 (l.2.1+1) (fun L => F L l.1.val l.1.property l.2.2 (l.2.1+1))
    (fun L => hCut L l.1.val l.1.property l.2.2 (l.2.1+1))).comp hp
  let c : ℂ := z^(l.2.1+1) * q
  let S := markedUVPositionSeed D g w 1 (.inr l)
  have hSeedDist : Tendsto (fun L => VectorMeasure.etvDist (U L l) S) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hSeed (a := ‖c‖ₑ) (Or.inr enorm_ne_top)
    rw [mul_zero] at h
    simpa only [S, markedUVPositionSeed_word, U, z, q, t, nativeUVMarkedMeasure, c, p,
      Function.comp_apply, VectorMeasure.etvDist, ← smul_sub, VectorMeasure.variation_smul,
      Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, enorm_eq_nnnorm] using h
  let price : ℝ≥0∞ := ENNReal.ofReal (ρ ^ l.1.val)
  have hPrice : price ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρ _)).ne'
  have hBound := ENNReal.Tendsto.const_mul hMass (a := price⁻¹)
    (Or.inr (ENNReal.inv_ne_top.mpr hPrice))
  rw [mul_zero] at hBound
  have hVDist : Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hT : 0 < (1 : ℝ) * (t * L) := by simpa only [one_mul] using mul_pos ht hL
    let : Fact (0 < (1 : ℝ) * (t * L)) := ⟨hT⟩
    let : Nonempty (Fin l.1.val ⊕ Fin 1) := ⟨.inr 0⟩
    have hWeight (x : (Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) :
        1 ≤ referenceUV_torusSteinerWeight ((1 : ℝ) * (t*L)) κ x :=
      referenceUV_torusSteinerWeight_one_le _ _ hκ x
    have hCoord : price * VectorMeasure.etvDist (U L l) (V l) ≤
        nativeJetMass (t*L) κ ρ 1 1 (fun _ => []) (U L l - V l) := by
      unfold nativeJetMass VectorMeasure.etvDist
      simp only [Real.sqrt_one, one_pow, mul_one, div_one]
      apply mul_le_mul' le_rfl
      rw [← lintegral_one]
      exact lintegral_mono fun x => hWeight (fun i => 1 • x i)
    have hTotal := hCoord.trans (ENNReal.le_tsum (f := fun k : NativeUVMarkedIndex =>
      nativeJetMass (t*L) κ ρ 1 1 (fun _ => []) (U L k - V k)) l)
    have hFin : price ≠ ⊤ := ENNReal.ofReal_ne_top
    simpa only [nativeJetFamilyMassAt, dite_eq_left hT, nativeJetFamilyMass, Pi.sub_apply,
      ← mul_assoc, ENNReal.inv_mul_cancel hPrice hFin, one_mul] using
      mul_le_mul' (le_refl price⁻¹) hTotal
  apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
  have hSum := hVDist.add hSeedDist
  rw [zero_add] at hSum
  refine le_antisymm (ge_of_tendsto hSum (Eventually.of_forall fun L => ?_)) bot_le
  rw [VectorMeasure.etvDist_comm (U L l) (V l)]
  exact VectorMeasure.etvDist_triangle _ _ _

/-- The signed positive UV words and one bare atom read the actual native
initial marked potential, on the raw seed labels used by the restored run. -/
theorem routeB_nativeMarkedUVSeed_hasSum_of_interaction
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (H : Alg (irDim (packet7InitialRadius D) L))
    (hH : NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile
      packet7Gaussian g (packet7InitialRadius D) L w H) :
    let c := packet7InitialRadius D
    let t := c / 2
    let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let q : ℂ := ((t * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹
    let row l := nativeSuccessorPairedJetWord c L (t*L) a l.2.2 (fun _ => []) (U l)
    (∀ z, HasSum (fun l => (basis _).coord z (row l)) ((basis _).coord z H)) →
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, HasSum (Sum.elim
      (fun _ : Unit => read (nativeSuccessorPairedJetWord c L (t*L) a
        (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) q)))
      (fun l => read (row l)))
      (read (gmt20NativeSourcePotential (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g w w 0 L)) := by
  classical
  intro c t a q row hRow read
  have hLinear (Z : Alg (irDim c L)) :
      read Z = ∑ z, (basis (irDim c L)).coord z Z * read (basis (irDim c L) z) := by
    conv_lhs => rw [← (basis (irDim c L)).sum_repr Z]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have hReadH : HasSum (fun l => read (row l)) (read H) := by
    rw [hLinear H]
    exact (hasSum_sum (s := Finset.univ) fun z _ =>
      (hRow z).mul_right (read (basis (irDim c L) z))).congr_fun fun l => hLinear (row l)
  have ht : 0 < t := packet7C3PositionScale_pos D
  have hdisc : 0 < (packet7C3Parameters D).sqrtDisc := (packet7C3Parameters D).sqrtDisc_pos
  have ha : a⁻¹ ^ 2 = ((t^3 * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ) := by
    simp only [a, inv_inv, ← Complex.ofReal_pow]
    rw [Real.sq_sqrt (show 0 ≤ t^3 * (packet7C3Parameters D).sqrtDisc by positivity)]
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hd' : ((packet7C3Parameters D).sqrtDisc : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hdisc.ne'
  have hq : q * a⁻¹^2 * ((L : ℂ) / ((t*L : ℝ) : ℂ))^2 = 1 := by
    rw [ha]
    dsimp only [q]
    push_cast
    field_simp
  rw [nativeSourceRestart_eq_free_add_of_uvInteractionLimit _ _ _ _
    (packet7InitialRadius_pos D) hL w hH, map_add, packet7C3_bareField_eq_one,
    Complex.ofReal_one, inv_one, one_smul]
  refine HasSum.sum ?_ ?_
  · change HasSum (fun _ : Unit => _) _
    rw [nativeSuccessorPairedJetWord_markedPairAtom _ _ _ hL.ne' _ _ _, hq, one_smul]
    exact hasSum_unique _
  · exact hReadH

/-- At the physical widths, the finite-period marked seed rows read the
actual native insertion and converge to the raw marked UV seed labels
of the lattice comparison. The bare atom is common to both sides. -/
theorem routeB_selectedNativeMarkedUVSeed_of_properWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κT κ d : ℝ, 0 < κT ∧ 0 < κ ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ ball (0 : ℂ) d → ∀ w : ℤˣ,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c / 2
      let T (L : ℝ) := t*L
      let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let labels := markedUVPositionLabels D w
      let V := markedUVPositionSeed D g w 1
      let Vplus := nativeUVMarkedMeasure (g / ((packet7C3Parameters D).discriminant : ℂ))
        (((t * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹)
        (fun f hf β => markedUVOrders D w f hf.1 β)
      ∃ U : ℝ → ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ,
        nativeJetPlaneFamilyMass (labels.degree 1) κ ρ 1 1 (labels.directions 1) V < ⊤ ∧
        Tendsto (fun L => nativeJetFamilyMassAt (fun l : NativeUVMarkedIndex => l.1.val)
          (T L) κ ρ 1 1 (fun _ _ => []) (fun l => U L l - Vplus l)) atTop (𝓝 0) ∧
        ∀ᶠ L : ℝ in atTop, ∀ [Fact (0 < T L)] [Fact (0 < (1 : ℝ)*T L)],
          nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) (T L) κT ρ 1 1
            (fun _ _ => []) (U L) < ⊤ ∧
          ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, HasSum (Sum.elim
            (fun _ : Unit => read (nativeSuccessorPairedJetWord c L (T L) a
              (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
              (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
                (((t * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹))))
            (fun k => read (nativeSuccessorPairedJetWord c L (T L) a k.2.2 (fun _ => []) (U L k))))
            (read (gmt20NativeSourcePotential (packet7C3Parameters D)
              packet7C3UVProfile c packet7Gaussian g w w 0 L)) := by
  let x := s.val / (4*(1+b*s.val))
  have hx : 0 < x := by unfold x; positivity [s.property, P.hb]
  let K := Icc x (1/2)
  have hK : K ⊆ Ioi 0 := fun _ h => hx.trans_le h.1
  obtain ⟨κ₀, d₀, C₀, hκ₀, hd₀, _, hPlane⟩ :=
    nativeUV_markedPlaneComparison_on_compact K isCompact_Icc hK ρ hρ
  obtain ⟨κT, dT, CT, hκT, hdT, _, hRaw⟩ :=
    selectedNativeUVInteraction_signedWords_with_pinnedLimits_eventually P ρ (zero_lt_one.trans_le hρ)
  refine ⟨κT, κ₀/2, min dT (s.val^2*d₀), hκT, half_pos hκ₀,
    lt_min hdT (by positivity [s.property]), ?_⟩
  intro i g hg w D c t T a labels V Vplus
  let Δ := (packet7C3Parameters D).discriminant
  let z := g / (Δ : ℂ)
  let q := ((t*(packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹
  have ht : 0 < t := packet7C3PositionScale_pos D
  have hw : t ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hz : ‖z‖ ≤ d₀ :=
    (norm_selected_div_discriminant_le P i g).trans ((div_le_iff₀ (sq_pos_of_pos s.property)).mpr
      (((mem_ball_zero_iff.mp hg).le.trans (min_le_right dT (s.val^2*d₀))).trans_eq (mul_comm _ _)))
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let χ : Fin 1 → Bool := fun _ => decide (w = 1)
  obtain ⟨F, hCut, hVol⟩ := hPlane ⟨t,hw⟩ top
  obtain ⟨V', hMass, hCmp⟩ := hVol χ z q hz t ht
  let U (L : ℝ) := nativeUVMarkedMeasure z q
    (fun f hf β r => F ⟨max 1 (t*L), le_max_left _ _⟩ f hf χ β r)
  have hV' (l : NativeUVMarkedIndex) : V' l = V (.inr l) :=
    routeB_nativeMarkedUVWords_eq_seed_of_massLimit D g w (half_pos hκ₀).le
      (zero_lt_one.trans_le hρ) (fun L f hf β r => F L f hf χ β r) V'
      (fun L f hf β r => hCut L f hf χ β r) hCmp l
  have hPlus (l : NativeUVMarkedIndex) : V' l = Vplus l :=
    (hV' l).trans (markedUVPositionSeed_word D g w l)
  simp only [hV'] at hMass
  simp only [hPlus] at hCmp
  refine ⟨U, ?_, hCmp, ?_⟩
  · unfold nativeJetPlaneFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · rw [tsum_eq_single () (fun l hl => (hl (Subsingleton.elim _ _)).elim)]
      rw [show V (.inl ()) = VectorMeasure.dirac 0 q from markedUVPositionSeed_contact D g w]
      simp only [VectorMeasure.variation_dirac, lintegral_smul_measure]
      have hW : Measurable (fun x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ =>
          referencePlanar_steinerWeight (κ₀/2) ((1 : ℝ) • x)) :=
        (referencePlanar_steinerWeight_measurable _).comp (measurable_const_smul _)
      change ENNReal.ofReal _ * (‖q‖ₑ •
        ∫⁻ x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ,
          referencePlanar_steinerWeight (κ₀/2) ((1 : ℝ) • x) ∂Measure.dirac 0) < ⊤
      rw [lintegral_dirac' _ hW]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
    · refine lt_of_le_of_lt ?_ (hMass.trans_lt ENNReal.ofReal_lt_top)
      apply ENNReal.tsum_le_tsum
      intro l
      let : Nonempty (Fin (labels.degree 1 (.inr l)) ⊕ Fin (1 : Fin 2).val) :=
        ⟨.inr ⟨0, by decide⟩⟩
      simp only [Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
      refine mul_le_mul' le_rfl (lintegral_mono fun p => ?_)
      exact referencePlanar_steinerWeight_mono_parameter _ _ (half_le_self hκ₀.le) p
  · have hgT := ball_subset_ball (min_le_left dT (s.val^2*d₀)) hg
    filter_upwards [hRaw i g hgT w, (tendsto_id.const_mul_atTop ht).eventually (eventually_ge_atTop 1),
      eventually_gt_atTop (0 : ℝ)] with L hRawL hL hLP
    intro _ _
    change 1 ≤ t*L at hL
    obtain ⟨H, μ, hUV, hM, _, hRead, B, hμ, hB⟩ := hRawL
    have he (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) (r : ℕ) :
        B f hf β r = F ⟨t*L,hL⟩ f hf χ β r :=
      packet7C3Seed_plane_eq_of_iteratedCutoffLimits (pure L)
        (fun _ M => nativeUVC3TopCoefficient (t*L) t Fact.out (packet7C3PositionScale_pos D)
          top 0 M r χ β (.inr 0)) (fun _ => B f hf β r) (fun _ => F ⟨t*L,hL⟩ f hf χ β r)
        _ _ (fun _ => hB f hf β r top) (fun _ => hCut ⟨t*L,hL⟩ f hf χ β r)
        (by simp [VectorMeasure.etvDist]) (by simp [VectorMeasure.etvDist])
    have hEq : μ = U L := by
      rw [hμ]
      funext l
      simp only [U, nativeUVMarkedMeasure, max_eq_right hL, he, z, q, t, Δ, c, D]
    rw [hEq] at hRead hM
    exact ⟨hM.trans_lt ENNReal.ofReal_lt_top,
      routeB_nativeMarkedUVSeed_hasSum_of_interaction D g w hLP (U L) H hUV hRead⟩

/-- The ordinary native input at shell zero has weighted period convergence
on the exact canonical rows of the sampled bulk's B1 symbol identity. -/
theorem routeB_selectedOrdinaryUVWords_read_of_cutoffLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let labels := nativePositionOrdinaryTrackSeedLabels.2
      let V : ∀ l : NativeCenteredZeroIndex,
        VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
        selectedOrdinaryUVSeedWords P i g 0
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∃ U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ L l, IsFiniteMeasure (U L l).variation) ∧
        nativeJetPlaneFamilyMass nativeCenteredZeroDegree κ ρ 1 1 (fun _ _ => []) V ≤
          ENNReal.ofReal (C*‖g‖) ∧
        Tendsto (fun L => nativeJetFamilyMassAt nativeCenteredZeroDegree (T L) κ ρ 1 1
          (fun _ _ => []) (U L - V)) atTop (𝓝 0) ∧
        (∀ᶠ L in atTop, ∀ hL : 0 < L,
          letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
          ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
            (∀ X, read (nativeReceivingLowModeProjection c L 0 X) = read X) →
            HasSum (fun l => read (nativeOrdinaryPairedJetWord c L (T L) a
              (labels.colors 0 l) (labels.directions 0 l) (U L l)))
              (read (gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g 0)
                (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g 0 L)))) := by
  obtain ⟨κ, hκ, hSeed⟩ := selectedPositionOrdinaryZeroSeed_maskedReads_and_mass_withCutoffLimits P
  obtain ⟨d, C, _, hd, hC, hData⟩ := hSeed ρ hρ
  refine ⟨κ/2, d, C, half_pos hκ, hd, hC, ?_⟩
  intro i g hg D c T labels V a
  obtain ⟨_, _, _, _, U, V', ⟨hEq, _⟩, hUFin, _, _, hCmp, hRead, _, hMass⟩ := hData i g hg
  have hv : V' = V := hEq
  subst V'
  have hSide : ∀ᶠ L in atTop, 1 ≤ T L :=
    (tendsto_id.const_mul_atTop (packet7InitialRadius_half_pos D)).eventually_ge_atTop 1
  refine ⟨U, hUFin, ?_, ?_, ?_⟩
  · refine le_trans ?_ hMass
    apply ENNReal.tsum_le_tsum
    intro l
    let : Nonempty (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) :=
      ⟨.inl ⟨0, labels.positive 0 l⟩⟩
    simp only [Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
    exact mul_le_mul' le_rfl (lintegral_mono fun p =>
      referencePlanar_steinerWeight_mono_parameter _ _ (half_le_self hκ.le) p)
  · apply hCmp.congr'
    filter_upwards [hSide] with L hL
    have hT : 0 < (1 : ℝ) * T L := by simpa only [one_mul] using zero_lt_one.trans_le hL
    rw [dite_eq_left (show 1 ≤ packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L from hL)]
    simp only [nativeJetFamilyMassAt, dite_eq_left hT, nativeJetFamilyMass, nativeJetMass,
      Real.sqrt_one, one_pow, one_mul, mul_one, div_one, one_smul, Pi.sub_apply]
    rfl
  · filter_upwards [hSide] with L hSideL hLP
    exact hRead L hLP hSideL

/-- At each retained subset, the oriented lattice contraction pays the
ordinary factorial, the marked incoming divisor, and the signed outgoing
probe conversion once. The marked root has the same source amplitude
in the unary and positive ordinary orders. -/
theorem routeB_weightedPlaneTerm_eq_signedOutgoingProbe
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (i : Fin 2) (weight : ℂ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2) (hdiv : nativeDivisor D g (j+1) ≠ 0)
    {r : ℕ} {f src : Fin (r+1) → ℕ} (col : ∀ v, Fin (f v) → Bool × Bool)
    (K : NativePositionRetainedSubset f col)
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (keepSource : Fin 1 → Σ v, Fin (src v))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation]
    (hmass : PlaneHistoryMass D g j K 0 dirs U 1)
    (trim : NativePositionTrim K.degree 1 (K.directions dirs)) :
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let amp : ℂ := (Real.sqrt ((packet7InitialRadius D / 2)^3 *
      (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let scale (v : Fin (r+1)) := if v = 0 then (nativeDivisor D g j)⁻¹ else 1
    let c (v : Fin (r+1)) := (if v = 0 then weight else 1) * scale v ^ (f v / 2)
    let O := K.coefficient (nativePositionShellGeometryP D g j) 0 dirs keepSource U scale 1
    IsFiniteMeasure O.variation →
    ((r.factorial : ℂ)⁻¹) * planeTerm D g j (m := 0) (fun d => (packet7C3SeedPhysicalFactor D d : ℂ))
        col (fun v => c v • (U v).map (fermionRestrict (f v) (src v))) dirs
        ![jetBlackLabel i, jetWhiteLabel i] 0 0 1 K =
      -(nativeDivisor D g (j+1) * (weight *
        routeBPlaneOutgoingProbe D g w (j+1) amp K.colors (K.directions dirs) O)) := by
  classical
  intro w amp scale c O hO
  have hC : ∏ v, c v = weight * ∏ v, scale v ^ (f v / 2) := by
    simp only [c, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  let O' := K.coefficient (nativePositionShellGeometryP D g j) 0 dirs keepSource U scale weight
  have hScaled : O' = weight • O := by
    have hRow := K.coefficient_eq_smul_unit (nativePositionShellGeometryP D g j)
      0 dirs keepSource U scale
    rw [show O' = _ from hRow weight, show O = _ from hRow 1, one_mul, smul_smul]
  let : IsFiniteMeasure O.variation := hO
  have hO' : IsFiniteMeasure O'.variation := by
    rw [hScaled, VectorMeasure.variation_smul]
    infer_instance
  let : IsFiniteMeasure O'.variation := hO'
  have hTerm := routeB_planeTerm_factorial_eq_signedOutgoingProbe_of_contactRead D g j i hz hdiv
    col K 0 dirs keepSource U scale c weight hC hmass trim hO'
    (packet8Density_planeOutgoingProbe_eq_markedContact D g w (j+1) K.colors _ O' trim)
  rw [hTerm]
  congr 2
  change routeBPlaneOutgoingProbe D g w (j+1) amp K.colors (K.directions dirs) O' = _
  rw [packet8Density_planeOutgoingProbe_eq_markedContact D g w (j+1) K.colors _ O' trim,
    packet8Density_planeOutgoingProbe_eq_markedContact D g w (j+1) K.colors _ O trim, hScaled]
  let l : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
  have hAmp := markedContactAmplitude_smul trim K.colors O weight l
  change nativePositionContactAmplitude trim nativePositionTrimGeometryP K.colors 1 (weight • O) l /
      nativeSourceUnitAtomAmplitude D g (j+1) =
    weight * (nativePositionContactAmplitude trim nativePositionTrimGeometryP K.colors 1 O l /
      nativeSourceUnitAtomAmplitude D g (j+1))
  rw [hAmp, mul_div_assoc]

/-- The retained-subset absolute sum of a positive ordinary order has
the same plane envelope as the fixed-word finite-period sum. -/
theorem routeB_planeMarkedTupleProbe_enorm_le_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r : ℕ} {f src : Fin (r+1) → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r →
      ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ v k, (dirs v k).length ≤ 2) → (∀ v, Even (f v)) →
      ∀ (keep : Fin 1 ≃ Σ v, Fin (src v)) (_hSlots : ∀ v, Nonempty (Fin (f v) ⊕ Fin (src v)))
        (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
        [∀ v, IsFiniteMeasure (U v).variation]
        (d : Fin (r+1) → ℂ) (b₀ : ℂ) (a A : ℝ), 0 < a → a + 4*Real.sqrt Γ ≤ A →
      (∀ v, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U v).variation) < ⊤) →
      ∀ (w : ℤˣ) (amp : ℂ),
      let price := 2 * ‖nativeDivisor D g (j+1)‖⁻¹ *
        (packet7InitialRadius D / 2)⁻¹^2 * ‖amp‖⁻¹^2 / a^2
      (∑' K : NativePositionRetainedSubset f β, ‖routeBPlaneOutgoingProbe D g w (j+1) amp
        K.colors (K.directions dirs)
        (K.coefficient (nativePositionShellGeometryP D g j) root dirs keep U d b₀)‖ₑ) ≤
      ENNReal.ofReal price * ‖b₀‖ₑ * ENNReal.ofReal θ^r *
        ∏ v, nativeJetPlaneFamilyMass (m := src v) (fun _ : Unit => f v) κ A R R
          (fun _ => dirs v) (fun _ => d v^(f v/2) • U v) := by
  classical
  obtain ⟨θ, Γ, κT, hθ, hΓ, hκT, hTorus⟩ := routeB_torusMarkedTupleProbe_enorm_le_of_inputMass P
  obtain ⟨κP, hκP, hPlane⟩ := routeB_retainedSubset_outgoingProbe_tendsto P
  refine ⟨θ, Γ, min κT κP, hθ, hΓ, lt_min hκT hκP, ?_⟩
  intro i g j D R hz κ hκ hCap r f src β hr root dirs hDirs hEven keep hSlots U _ d b₀ a A ha hReserve
    hMass w amp price
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop
  let : l.NeBot := comap_val_atTop_neBot
  let T (L : Ioi (0 : ℝ)) := packet7InitialRadius D / 2 * L.val
  have hT (L : Ioi (0 : ℝ)) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
  have hIndex : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) l atTop := tendsto_comap
  have hπ : ∀ᶠ L in l, Real.pi / T L ≤ R :=
    (tendsto_const_nhds.div_atTop
      ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr hIndex)).eventually_le_const hR
  let row (L : Ioi (0 : ℝ)) (K : NativePositionRetainedSubset f β) :=
    haveI : Fact (0 < T L) := ⟨hT L⟩
    nativeOutgoingProbe D g w L.val (j+1)
      (nativeSuccessorPairedJetWord (packet7InitialRadius D) L.val (T L) amp
        K.colors (K.directions dirs)
        (K.coefficient (nativePositionShellGeometryT D g j L.val) root dirs keep U d b₀))
  have hBound : ∀ᶠ L in l, (∑' K, ‖row L K‖ₑ) ≤
      ENNReal.ofReal price * ‖b₀‖ₑ * ENNReal.ofReal θ^r *
        ∏ v, nativeJetPlaneFamilyMass (m := src v) (fun _ : Unit => f v) κ A R R
          (fun _ => dirs v) (fun _ => d v^(f v/2) • U v) := by
    filter_upwards [hIndex.eventually (eventually_zeroMode_mem D), hπ] with L hm hπL
    let : Fact (0 < T L) := ⟨hT L⟩
    let : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
    refine (hTorus i g j hz L.property κ hκ (hCap.trans (min_le_left ..)) hm hπL
      β hr root dirs hDirs hEven keep U d b₀ a A ha hReserve w amp).trans ?_
    apply mul_le_mul' le_rfl
    apply Finset.prod_le_prod
    intro v _
    calc
      nativeJetMass (T L) κ A R R (dirs v) (d v^(f v/2) • U v) =
        nativeJetFamilyMassAt (m := src v) (fun _ : Unit => f v) (T L) κ A R R
          (fun _ => dirs v) (fun _ => d v^(f v/2) • U v) := by
        simp only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR (hT L)), nativeJetFamilyMass]
        rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      _ ≤ _ := nativeJetFamilyMassAt_le_plane _ (fun _ => hSlots v) _ _ _ _ _ hκ _ _
  refine le_of_tendsto ?_ hBound
  simp only [tsum_fintype]
  apply tendsto_finsetSum
  intro K _
  exact continuous_enorm.continuousAt.tendsto.comp
    (hPlane i g j hz K root dirs hDirs keep hSlots hEven U d b₀ κ hκ
      (hCap.trans (min_le_right ..)) hMass w amp)

/-- A positive native order reads either output chirality of a signed
marked input on its own incoming colour labels. -/
theorem routeB_nativeOutgoingProbe_order_hasSum_of_maskedInputs_at_chirality
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (u w : ℤˣ) (j n : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L))]
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (hDirs : ∀ m l k, (labels.directions m l k).length ≤ 2)
    (U : NativePositionWords labels) [∀ m l, IsFiniteMeasure (U m l).variation] :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := nativeReceivingCovariance D g L j
    let B := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j)
      (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g j L)
    let S := gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g u u j L
    let Q := nativeReceivingLowModeProjection c L j
    let word (m : Fin 2) (l : I m) := nativeSuccessorPairedJetWord c L T a
      (labels.colors m l) (labels.directions m l) (U m l)
    let row (p : NativePositionShellTuple I 1 n)
        (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
          (fun k => labels.colors _ (p k))) (d : Fin (n+1) → ℂ) :=
      K.coefficient (nativePositionShellGeometryT D g j L) 0 (fun k => labels.directions _ (p k))
        (nativePositionTupleSource (m := 1) (r := n)) (fun k => U _ (p k)) d 1
    let d (k : Fin (n+1)) := if nativePositionTupleSector 1 k = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let read := nativeOutgoingProbe D g w L (j+1)
    planeNorm (adaptedMode L (0,0)) ≤ c / 2^j →
    (∀ u, Summable (fun l => ‖(basis _).coord u (Q (word 0 l))‖)) →
    (∀ u, HasSum (fun l => (basis _).coord u (Q (word 0 l))) ((basis _).coord u (Q B))) →
    (∀ u, Summable (fun l => ‖(basis _).coord u (Q (word 1 l))‖)) →
    (∀ u, HasSum (fun l => (basis _).coord u (Q (word 1 l))) ((basis _).coord u (Q S))) →
    (∀ p K, IsFiniteMeasure (row p K (fun _ => 1)).variation) →
    HasSum (fun p : NativePositionShellTuple I 1 n => ∑' K,
      read (nativeSuccessorPairedJetWord c L T a K.colors
        (K.directions (fun k => labels.directions _ (p k))) (row p K d)))
      (read (coeff n (markedStepLogSeries (partialWick C)
        (substitute B) (substitute (rescaleEven (nativeDivisor D g j)⁻¹ S))))) := by
  classical
  intro D c T a C B S Q word row d read hmesh hY hYS hZ hZS hFinite
  have hRead (x : Alg (irDim c L)) : read (Q x) = read x :=
    nativeOutgoingProbe_lowModeProjection D g w L j (j+1) hmesh x
  have h := nativeMarkedOrder_hasSum_of_maskedRows D g u L j n
    (word 0) (word 1) hY hYS hZ hZS read hRead
  let e := nativePositionRootedTupleEquiv (I := I) 1 n
  refine (e.symm.hasSum_iff.mpr h).congr_fun fun p => ?_
  let : Fintype (NativePositionRetainedSubset (fun k => labels.degree _ (p k))
      (fun k => labels.colors _ (p k))) := nativePositionRetainedSubsetFintype
  rw [tsum_fintype]
  have hTuple := routeB_nativeOutgoingProbe_tuple_eq_dividedCumulant_of_finite P i g w j hz hL
    (fun k => labels.even _ (p k)) (fun k => labels.colors _ (p k))
    (fun k => labels.directions _ (p k)) (fun k l => hDirs _ _ l)
    (nativePositionTupleSource (m := 1) (r := n)) (fun k => U _ (p k)) d (hFinite p)
  refine hTuple.trans ?_
  have hUnit : rescaleEven (m := irDim c L) 1 = LinearMap.id := by
    apply (basis (irDim c L)).ext
    intro u
    simp [rescaleEven]
  have hInput : (fun k => rescaleEven (d k) (word _ (p k))) =
      Fin.cons (rescaleEven (nativeDivisor D g j)⁻¹ (word 1 (p 0)))
        (fun k : Fin n => word 0 (p k.succ)) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [d, nativePositionTupleSector]
    · simp [d, nativePositionTupleSector, hUnit]
  let tested (x : Fin (n+1) → Alg (irDim c L)) :=
    (n.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal C) (fun k => splitAlg (substitute (x k)))))
  change tested (fun k => rescaleEven (d k) (word _ (p k))) = _
  exact (congrArg tested hInput).trans rfl

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Filter TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- On the compact-width realization, the restored prepared ordinary
sector is the sampled bulk on the selected native member at every shell. -/
theorem routeBRestoredInitialOrdinaryQuartic_preparedOrdinary_eq_selected_of_compactLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    {K : Set ℝ} (hpos : K ⊆ Ioi 0) (V : K → RouteBReferenceOrders)
    (hV : ∀ f (hf : 2 ≤ f) α,
      let o : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
      ∃ (U : K → Ici (1 : ℝ) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (C δ : ℝ≥0∞), C ≠ ⊤ ∧ 0 < δ ∧
        (∀ (w : K) (L : Ici (1 : ℝ)) top M,
          let hL := zero_lt_one.trans_le L.property
          letI : Fact (0 < L.val) := ⟨hL⟩
          (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 α o)) ≤
              C * (3/4 : ℝ≥0∞)^M) ∧
        (∀ r η, 0 < η → ∀ᶠ L in (atTop : Filter (Ici (1 : ℝ))), ∀ w : K,
          VectorMeasure.etvDist (U w L r) (V w f 0 hf Fin.elim0 α r) ≤ η))
    (wide g : ℝ) (c : Fin 3 → Fin 2 → ℂ) :
    let A := movingNativeChart (P.O i.1 i.2)
    let D := packet7C3SelectedChart P i
    ∀ hw : packet7InitialRadius D / 2 ∈ K,
      let V₀ := V ⟨_, hw⟩
      ∀ hfin,
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
        let X := (routeBRestoreInitialOrdinaryQuartic A g
          (routeBOrientedTaylorRun A wide g c V₀ hfin)).toPrimitive
        ∀ j, X.sourcePrepared j [] = (bulk D (selectedOrdinaryUVEndpoint P i) g j).value := by
  classical
  intro A D hw V₀ hfin hRatio X j
  let ν (f : ℕ) (α : Fin f → Bool × Bool) :=
    if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
      routeBReferenceUVMeasure D g V₀ f 0 hf Fin.elim0 α (hfin f 0 hf Fin.elim0 α)
    else 0
  have hν : ν = selectedOrdinaryUVEndpoint P i g := by
    funext f α
    by_cases hf : 2 ≤ f
    · simp only [ν, dite_eq_left hf]
      exact routeB_referenceOrdinaryMeasure_eq_selected_of_compactLimits P i hpos V hV g f hf α
        hw (hfin f 0 hf Fin.elim0 α)
    · simp only [ν, selectedOrdinaryUVEndpoint, dite_eq_right hf]
  have h := routeBRestoredInitialOrdinaryQuartic_preparedOrdinary_eq_bulk
    A wide g c V₀ hfin hRatio j
  change X.sourcePrepared j [] = (bulk D (fun _ => ν) g j).value at h
  rw [h]
  unfold bulk
  rw [hν]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
