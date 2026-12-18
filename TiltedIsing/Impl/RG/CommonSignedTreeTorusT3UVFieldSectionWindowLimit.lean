-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPrincipalWindowGauge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldWindowMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetSignedWindows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionMemberMass

/-! # Identifying the exhausted section comparison with the derivative window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach Topology

attribute [local instance] uvFieldPlanarSectionMemberOccurrenceOrder

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" => (SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)))

/-- A finite planar section containing the pinned receiving origin.
Its cutoff grows with the first component of the product filter. -/
@[expose] def uvFieldPlanarSectionSites (sites : ℕ ≃ Pt) (m : ℕ) : Finset Pt :=
  insert 0 ((Finset.range m).image sites)

theorem uvFieldPlanarSectionSites_eventually_contains
    (sites : ℕ ≃ Pt) (V : Finset Pt) :
    ∀ᶠ t in 𝓕, V ⊆ uvFieldPlanarSectionSites sites t.1 := by
  have h : ∀ᶠ m in (atTop : Filter ℕ), ∀ v ∈ V, v ∈ uvFieldPlanarSectionSites sites m := by
    apply (Filter.eventually_all_finset V).2
    intro v _
    filter_upwards [eventually_ge_atTop (sites.symm v + 1)] with m hm
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨sites.symm v, Finset.mem_range.mpr (by omega),
      sites.apply_symm_apply v⟩
  exact tendsto_fst.eventually h

/-- The exact derivative window on the two original primitive cutoffs.
The empty planar row is subtracted at order zero before any estimate
or exterior projection. -/
@[expose] noncomputable def physicalT3UVSignedDerivativeWindow
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (r : ℝ)
    (t : Window) (k : ℕ) (j : FiniteVolumeJetIndex Γ[T]) : ℂ :=
  let O := P.O i y
  let D := physicalNativeShellChart (movingNativeChart O)
  let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites
  let plane (patch : Finset HexVertex) (k : ℕ) := uvFieldPlanarTaggedImageRow G D g (K patch) k
  physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix (P.cut i) r
    (uvNativeFieldEndpointWindow T t.1) k j -
    (plane t.2 k j - (if k = 0 then plane ∅ 0 else 0) j)

/-- The finite-section derivative comparison uses the same primitive
patches and projects every planar child to the section before its
signed root and receiving image sums. The exact signed same-tree
formula for its positive orders is supplied by the finite-section readback. -/
@[expose] noncomputable def physicalT3UVSectionDerivativeComparison
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (r : ℝ)
    (sectionSites : Window → Finset Pt) (t : Window) (k : ℕ) (j : FiniteVolumeJetIndex Γ[T]) : ℂ :=
  let O := P.O i y
  let D := physicalNativeShellChart (movingNativeChart O)
  let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites
  match k with
  | 0 => 0
  | l+1 =>
    let Ksec (a : ℕ) := vacuumPlanarSpatialRestrict (sectionSites t) (fun _ => K t.2 a) []
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix (P.cut i) r
      (uvNativeFieldEndpointWindow T t.1) (l+1) j - uvFieldPlanarTaggedImageRow G D g Ksec (l+1) j

/-- The comparison's order-zero row is exactly zero at every cutoff. -/
theorem physicalT3UVSignedDerivativeWindow_zero
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (r : ℝ)
    (t : Window) (j : FiniteVolumeJetIndex Γ[T]) :
    physicalT3UVSignedDerivativeWindow Q P i y sites hT G frame ix r t 0 j = 0 := by
  simpa only [physicalT3UVSignedDerivativeWindow, ite_true] using
    physicalT3_uvSignedDerivativeWindow_orderZero Q P i y sites hT G frame ix r
      (uvNativeFieldEndpointWindow T t.1) t.2 j

/-- The positive-order finite-section identity and the vanishing section
omission identify the comparison with the exact centered derivative window
on the original product filter. The finite-section identity is used only
at the signed chart coordinate. -/
theorem physicalT3_uvSectionComparison_sub_derivativeWindow_tendsto_zero_of_readback
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (r : ℝ)
    (Klimit : ℕ → Raw) (sectionSites : Window → Finset Pt)
    (hSection : ∀ V : Finset Pt, ∀ᶠ t in 𝓕, V ⊆ sectionSites t)
    (comparison : Window → ℕ → FiniteVolumeJetIndex Γ[T] → ℂ)
    (hZero : ∀ j, (fun t => comparison t 0 j) =ᶠ[𝓕] fun _ => 0) :
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites
    let Ksec (t : Window) (k : ℕ) := vacuumPlanarSpatialRestrict (sectionSites t)
      (fun _ => K t.2 k) []
    let sectioned (t : Window) (k : ℕ) := uvFieldPlanarTaggedImageRow G D g (Ksec t) k
    ∀ (E : Raw) {κ ρ scale : ℝ}, 0 ≤ κ → 0 < ρ → 0 < scale →
    Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ scale u.1 u.2) →
    (∀ j d a x, Tendsto (fun t => K t j d a x) atTop (𝓝 (Klimit j d a x))) →
    (∀ (k : ℕ) t d a x, ∑ j : Fin (k+1), ‖K t j.val d a x‖ ≤ ‖E d a x‖) →
    (∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (x : Fin d.external → Pt)
      (σ : Equiv.Perm (Fin d.external)), Summable (fun h =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ σ) (x ∘ σ) h‖)) →
    (∀ k j, ∀ᶠ t in 𝓕,
      comparison t (k+1) j =
        physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix (P.cut i) r
          (uvNativeFieldEndpointWindow T t.1) (k+1) j - sectioned t (k+1) j) →
    ∀ k j, Tendsto (fun t => comparison t k j -
      physicalT3UVSignedDerivativeWindow Q P i y sites hT G frame ix r t k j) 𝓕 (𝓝 0) := by
  intro O D g K Ksec sectioned E κ ρ scale hκ hρ hs hMass hLimit hBound hHistory hRead k j
  cases k with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [hZero j] with t ht
    rw [physicalT3UVSignedDerivativeWindow_zero, ht, sub_zero]
  | succ k =>
    have h := uvFieldPlanarTaggedImageRow_sectionDefect_tendsto_zero_of_childMass
      G D g E hκ hρ hs hMass (k+1) (fun t : Window => K t.2) Klimit sectionSites hSection
      (fun k d a x => (hLimit k d a x).comp tendsto_snd)
      (fun t => hBound (k+1) t.2) hHistory j
    apply h.congr'
    filter_upwards [hRead k j] with t ht
    rw [ht]
    simp only [physicalT3UVSignedDerivativeWindow, Nat.succ_ne_zero, ite_false, Pi.zero_apply,
      sub_zero]
    change _ = (_ - sectioned t (k+1) j) -
      (_ - uvFieldPlanarTaggedImageRow G D g (K t.2) (k+1) j)
    rw [sub_sub_sub_cancel_left]

/-- The actual finite sections exhaust the exact periodized derivative
window on the product filter, with the native cutoffs unchanged. The
planar child majorant is the one used for the finite section readback. -/
theorem physicalT3_uvSectionDerivativeComparison_sub_derivativeWindow_tendsto_zero_of_childMass
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (r : ℝ)
    (Klimit : ℕ → Raw) (sectionSites : Window → Finset Pt)
    (hSection : ∀ V : Finset Pt, ∀ᶠ t in 𝓕, V ⊆ sectionSites t) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites
    ∀ (E : Raw) {κ ρ scale : ℝ}, 0 ≤ κ → 0 < ρ → 0 < scale →
    Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ scale u.1 u.2) →
    (∀ j d a x, Tendsto (fun t => K t j d a x) atTop (𝓝 (Klimit j d a x))) →
    (∀ (k : ℕ) t d a x, ∑ j : Fin (k+1), ‖K t j.val d a x‖ ≤ ‖E d a x‖) →
    (∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (x : Fin d.external → Pt)
      (σ : Equiv.Perm (Fin d.external)), Summable (fun h =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ σ) (x ∘ σ) h‖)) →
    ∀ k j, Tendsto (fun t =>
      physicalT3UVSectionDerivativeComparison Q P i y sites hT G frame ix r sectionSites t k j -
        physicalT3UVSignedDerivativeWindow Q P i y sites hT G frame ix r t k j) 𝓕 (𝓝 0) := by
  intro O g K E κ ρ scale hκ hρ hs hMass hLimit hBound hHistory
  let comparison := physicalT3UVSectionDerivativeComparison Q P i y sites hT G frame ix r sectionSites
  exact physicalT3_uvSectionComparison_sub_derivativeWindow_tendsto_zero_of_readback
    Q P i y sites hT G frame ix r Klimit sectionSites hSection comparison
    (fun _ => Eventually.of_forall fun _ => rfl) E hκ hρ hs hMass hLimit hBound hHistory
    (fun _ _ => Eventually.of_forall fun _ => rfl)

/-- The physical member's planar envelope supplies the cofinal section
identification on the exact derivative windows. This uses the same
compensated child bounds as the finite planar readback. -/
theorem physicalT3_uvSectionDerivativeComparison_tendsto_exact_of_memberEnvelope
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (E : JetKernel (P.O i y).shell.p)
    (hEnv : ∀ n (γ : Fin n → JetLeg) (z : Fin n → Pt),
      ‖E.value n γ z‖ =
        ‖coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
          (vacuumPlanarOuterOrdinaryEnvelope Q (P.K i) P.packingSize (P.packing i) sites y)
          (P.O i y).shell.p) n γ z‖)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (rNative : ℝ)
    {κ ρ Ci Cg Cp : ℝ} (hρ : 0 < ρ) :
    let O := P.O i y
    let r := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let A := vacuumPlanarCompensatedEnvelope E
      (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val))
    JetKernelTreeShellControl g κ r Ci Cg →
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    κ * Real.sqrt r ≤ a.val → r ≤ 1 →
    A.FiniteAt κ ρ r →
    1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    (Ci / Cg) * (A.normAt κ ρ r).toReal / 2 < 1 →
    ∀ k j, Tendsto (fun t =>
      physicalT3UVSectionDerivativeComparison Q P i y sites hT G frame ix rNative
        (fun t => uvFieldPlanarSectionSites sites t.1) t k j -
      physicalT3UVSignedDerivativeWindow Q P i y sites hT G frame ix rNative t k j) 𝓕 (𝓝 0) := by
  intro O r g A control hPoint hSpatial hScale hFinite hUnary hReserve hSmall
  obtain ⟨hMass, hBound, hHistory⟩ := physicalT3_uvPlanarSection_historyMass_of_memberEnvelope
    Q P i y sites a c B hB hbound E hEnv hρ control hPoint hSpatial hScale hFinite
    hUnary hReserve hSmall
  let Klimit (k : ℕ) := (physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound k).value
  exact physicalT3_uvSectionDerivativeComparison_sub_derivativeWindow_tendsto_zero_of_childMass
    Q P i y sites hT G frame ix rNative Klimit (fun t => uvFieldPlanarSectionSites sites t.1)
    (uvFieldPlanarSectionSites_eventually_contains sites) A.value control.kappa_nonneg hρ
    (half_pos control.scale_pos) hMass
    (fun k n α x => physicalT3_nativeUVPlanarCompensatedWindow_tendsto_of_outputBounds
      Q P i y sites a c B hB hbound k n α x) hBound hHistory

/-- The S-8 input for the exhaustion step is a single joint chart mass
bound on the finite-section comparison. Coordinatewise agreement in
the limit transfers this bound to the exact windows with a strict reserve.
The weights are taken before the exterior projection. -/
theorem physicalT3_uvDerivativeWindow_chartMass_le_of_sectionComparison_and_S8Mass
    {Γ : AddSubgroup Pt} (κ ρ scale : ℝ) {C B : ℝ} (hCB : C < B)
    (comparison window : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (row : ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (hWindow : ∀ k j, Tendsto (fun t => window t k j) 𝓕 (𝓝 (row k j)))
    (hSection : ∀ k j, Tendsto (fun t => comparison t k j - window t k j) 𝓕 (𝓝 0))
    (hS8Mass : ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ), ∀ᶠ t in 𝓕,
      ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 * ‖comparison t p.1 p.2‖ ≤ C) :
    ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ), ∀ᶠ t in 𝓕,
      ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 * ‖window t p.1 p.2‖ ≤ B := by
  have hComparison (k : ℕ) (j : FiniteVolumeJetIndex Γ) :
      Tendsto (fun t => comparison t k j) 𝓕 (𝓝 (row k j)) := by
    simpa only [sub_add_cancel, zero_add] using (hSection k j).add (hWindow k j)
  apply physicalT3_uvReceivingWindow_chartMass_le_of_limitMass Γ κ ρ scale hCB window row hWindow
  intro I
  exact le_of_tendsto (tendsto_finsetSum I fun p _ =>
    tendsto_const_nhds.mul (hComparison p.1 p.2).norm) (hS8Mass I)

/-- S-8 for the finite-section family, in the native chart units.
The cap applies to a finite set of connected orders and pinned receiving
coordinates after the signed history and image sums. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] def PhysicalT3UVSectionS8Mass
    (Γ : AddSubgroup Pt) (κ ρ scale period C rate δ : ℝ)
    (comparison : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ) : Prop :=
  ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ), ∀ᶠ t in 𝓕,
    ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 * ‖comparison t p.1 p.2‖ ≤
      C * δ * Real.exp (-rate * Real.sqrt (period * scale))

/-- Transfer S-8 to the exact derivative windows on the original
product filter using the same rate, chart weights and pinned coordinates. -/
theorem physicalT3_uvDerivativeWindow_chartMass_le_of_S8Mass
    {Γ : AddSubgroup Pt} (κ ρ scale period : ℝ)
    {C B rate δ : ℝ} (hCB : C < B) (hδ : 0 < δ)
    (comparison window : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (row : ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (hWindow : ∀ k j, Tendsto (fun t => window t k j) 𝓕 (𝓝 (row k j)))
    (hSection : ∀ k j, Tendsto (fun t => comparison t k j - window t k j) 𝓕 (𝓝 0))
    (hS8Mass : PhysicalT3UVSectionS8Mass Γ κ ρ scale period C rate δ comparison) :
    PhysicalT3UVSectionS8Mass Γ κ ρ scale period B rate δ window :=
  physicalT3_uvDerivativeWindow_chartMass_le_of_sectionComparison_and_S8Mass (Γ := Γ) κ ρ scale
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hCB hδ) (Real.exp_pos _))
    comparison window row hWindow hSection hS8Mass

end TiltedIsing.Impl.RG.Packet3
