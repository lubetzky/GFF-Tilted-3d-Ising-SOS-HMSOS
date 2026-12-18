-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceReceivers
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePrice
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldResolvent
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import TiltedIsing.Impl.RG.InfraredTorusPeriodization
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalImageSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusWhite
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionLineMarks
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionCovariancePairingRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortPairGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortDegreeBBFDifference
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeBudgetInputs

import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortCarrier

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Weak51 PhysicalT3Successor
open scoped Matrix Topology ENNReal InnerProductSpace

attribute [local instance] Classical.propDecidable

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))

variable {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
  {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
  {P : VacuumPacketOneMember W support s b} {β : ℝ}

/-- A pointwise plane profile supplies the limiting receiving entry at a specified chart
slot. The pin evaluates the profile at zero, and each free slot uses its twisted images. -/
theorem uvSectionS8ShortImageReceiver_tendsto_of_slotProfile
    (d : UVSectionS8PhysicalDatum F P β) (j : FiniteVolumeJetIndex Γ[d.T])
    (p : Fin (Fintype.card X[d.T]) × Fin 2) (q : Fin (j.1 + 2))
    (profile : Pt → ℂ) (bound : Pt → ℝ) :
    let V (t : Window) := uvFieldPlanarSectionSites d.sites t.1
    let entry (t : Window) (x : Pt) :=
      if hx : x ∈ V t then (uvSectionS8PrincipalMatrixData d t).2 p (j.2.1 q, ⟨x, hx⟩) else 0
    let phase (i : Fin (j.1 + 1)) :=
      finiteVolumeBBFGridRowPhase Γ[d.T]
        (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
        (j.2.1 i.succ).1
    (∀ x, Tendsto (fun t => entry t x) 𝓕 (𝓝 (profile x))) →
    Summable bound → (∀ᶠ t in 𝓕, ∀ x, ‖entry t x‖ ≤ bound x) →
    Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p q) 𝓕
      (𝓝 (Fin.cases (profile 0)
        (fun i => infraredTwistedPeriodization Γ[d.T] (phase i) profile (j.2.2 i)) q)) := by
  classical
  induction q using Fin.cases with
  | zero =>
      intro V entry phase hPoint _ _
      have hRoot (t : Window) : 0 ∈ V t := by simp [V, uvFieldPlanarSectionSites]
      simpa only [uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_zero,
        Fin.cases_zero, entry, dite_eq_left (hRoot _)] using hPoint 0
  | succ i =>
      intro V entry phase hPoint hSum hBound
      simp only [Fin.cases_succ]
      let image (u : Γ[d.T]) := infraredTorusImageEquiv Γ[d.T] (j.2.2 i, u)
      let term (t : Window) (u : Γ[d.T]) := phase i u * entry t (image u)
      have hInjective : Function.Injective image := fun _ _ h =>
        congrArg Prod.snd ((infraredTorusImageEquiv Γ[d.T]).injective h)
      have hPhase (u : Γ[d.T]) : ‖phase i u‖ = 1 :=
        finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ[d.T]
          (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))).shell.p
          (torusFirstStepOrientationCharacter d.G.twist)⁻¹
          (fun γ => by simp [torusFirstStepOrientationCharacter_norm]) (j.2.1 i.succ).1 u
      have hDom : ∀ᶠ t in 𝓕, ∀ u, ‖term t u‖ ≤ bound (image u) := by
        filter_upwards [hBound] with t ht u
        simpa only [term, norm_mul, hPhase, one_mul] using ht (image u)
      have hLim := tendsto_tsum_of_dominated_convergence (hSum.comp_injective hInjective)
        (fun u => tendsto_const_nhds.mul (hPoint (image u))) hDom
      refine hLim.congr' (Eventually.of_forall fun t => ?_)
      have hSupport : Function.support (term t) ⊆ {u | image u ∈ V t} := by
        intro u hu
        by_contra hout
        exact hu (by simp [term, entry, show image u ∉ V t from hout])
      change ∑' u, term t u = _
      rw [← tsum_subtype_eq_of_support_subset hSupport]
      change (∑' u : UVFieldTailImage (V t) (j.2.2 i), term t u.val) = _
      rw [tsum_fintype]
      simp only [uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_succ]
      apply Finset.sum_congr rfl
      intro u _
      simp only [term, entry, dite_eq_left (show image u.val ∈ V t from u.property), phase, image]

/-- The black receiving limit is the reduced resolvent profile at the pin and its
twisted periodization at every free slot. -/
theorem uvSectionS8ShortImageReceiver_black_tendsto
    (d : UVSectionS8PhysicalDatum F P β)
    {M a a' κ Ci Cg : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (ha : 0 < a) (ha' : 0 ≤ a') (hExt : a' ≤ P.C.externalExponent)
    (hrate : 2 * a' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < a')
    (j : FiniteVolumeJetIndex Γ[d.T]) (q : Fin (j.1 + 2))
    (i : Fin (Fintype.card X[d.T])) (f : Fin 2)
    (hLetter : j.2.1 q = (jetBlackLabel f, JetMultiIndex.zero)) :
    let O := P.O d.i d.y
    let owner := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
    let K := (P.K d.i).externalKernel d.y
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel f) (O.shell.p f)
    let τ := d.G.flavorTwist O f
    let R := uvKernelRes (fun x => -uvSectionReducedKernel (sourceFastSetup (P.fast d.i) d.y) O f x)
    let profile (x : Pt) :=
      (Real.sqrt P.C.scale : ℂ) * (τ owner * uvKernelConv (uvKernelTwist phase⁻¹ K) R (owner - x))
    Tendsto (fun t => uvSectionS8ShortImageReceiver d t j (i, 1) q) 𝓕
      (𝓝 (Fin.cases (profile 0) (fun l =>
        infraredTwistedPeriodization Γ[d.T] ((τ⁻¹).compAddMonoidHom Γ[d.T].subtype)
          profile (j.2.2 l)) q)) := by
  intro O owner K phase τ R profile
  obtain ⟨major, _, hSum, hBound⟩ := uvSectionS8PrincipalReceiver_eventually_summable_majorant_of_rate
    d H ha ha' hExt hrate hsmall hscale hgap (i, 1) (j.2.1 q)
  have hLimit := uvSectionS8ShortImageReceiver_tendsto_of_slotProfile d j (i, 1) q profile major
    (fun x => by
      rw [hLetter]
      exact uvSection_shortPrincipalBlackReceiver_tendsto_profile d hM i f x)
    hSum hBound
  cases q using Fin.cases with
  | zero => exact hLimit
  | succ l =>
      dsimp only [Fin.cases_succ] at hLimit ⊢
      convert hLimit using 4
      rw [hLetter]
      fin_cases f <;> rfl

/-- The white receiving limit keeps the direct term and the differentiated
absorbing term in the same forward displacement profile. -/
theorem uvSectionS8ShortImageReceiver_white_tendsto
    (d : UVSectionS8PhysicalDatum F P β)
    {M a a' κ Ci Cg : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (ha : 0 < a) (ha' : 0 ≤ a') (hExt : a' ≤ P.C.externalExponent)
    (hrate : 2 * a' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < a')
    (j : FiniteVolumeJetIndex Γ[d.T]) (q : Fin (j.1 + 2))
    (i : Fin (Fintype.card X[d.T])) (f : Fin 2) (m : Option (Fin 2))
    (hLetter : j.2.1 q = (jetWhiteLabel f, m.elim JetMultiIndex.zero JetMultiIndex.unit)) :
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let owner := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
    let K := (P.K d.i).externalKernel d.y
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel f) (O.shell.p f)
    let τ := d.G.flavorTwist O f
    let R := uvKernelRes (fun x => -uvSectionReducedKernel S O f x)
    let L := uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero
    let c := lastMode_compensatingJetCoefficient S f m
    let row := uvKernelConv (uvKernelTwist phase⁻¹ K) (uvKernelConv R L)
    let profile (x : Pt) :=
      (torusFirstStepModeGauge d.G.twist * (Real.sqrt P.C.scale : ℂ)⁻¹) *
        ((τ⁻¹) owner * ((if m = none then uvKernelTwist phase⁻¹ K (x - owner) else 0) -
          c * row (x - owner)))
    Tendsto (fun t => uvSectionS8ShortImageReceiver d t j (i, 0) q) 𝓕
      (𝓝 (Fin.cases (profile 0) (fun l =>
        infraredTwistedPeriodization Γ[d.T] (τ.compAddMonoidHom Γ[d.T].subtype)
          profile (j.2.2 l)) q)) := by
  intro O S owner K phase τ R L c row profile
  obtain ⟨major, _, hSum, hBound⟩ := uvSectionS8PrincipalReceiver_eventually_summable_majorant_of_rate
    d H ha ha' hExt hrate hsmall hscale hgap (i, 0) (j.2.1 q)
  have hLimit := uvSectionS8ShortImageReceiver_tendsto_of_slotProfile d j (i, 0) q profile major
    (fun x => by
      rw [hLetter]
      exact uvSection_shortPrincipalWhiteReceiver_tendsto_profile d hM H i f m x)
    hSum hBound
  cases q using Fin.cases with
  | zero => exact hLimit
  | succ l =>
      dsimp only [Fin.cases_succ] at hLimit ⊢
      convert hLimit using 4
      rw [hLetter]
      have hColour : (jetWhiteLabel f).val % 2 ≠ 0 := by fin_cases f <;> decide
      have hFlavour : infraredLabelFlavor (jetWhiteLabel f) = f := by fin_cases f <;> rfl
      simp only [finiteVolumeBBFGridRowPhase, hColour, hFlavour, ite_false]
      rfl

/-- Summing the first changes over free receiving coordinates leaves two prices at the
inverse pin. The intact native factor multiplies the receiver defect. The covariance
marks multiply the principal receiver at the pin. -/
theorem outerBBFFirstChanges_pinnedChartSum_le
    {V : Type*} [Fintype V] [LinearOrder V] {m ne n : ℕ}
    (tree : Finset (ForestPair V)) (bs ws : Fin m → V)
    (hist : ContractionHistory m tree.toList.length) (sign : ℂ)
    (endpoint : Fin ne → ℂ) (C C₀ : Matrix (Fin m) (Fin m) ℂ)
    {A B : Type*} [Fintype A] [Fintype B] [Zero B]
    (σ : Equiv.Perm (Fin (n + 1))) (weight : A → ℝ) (hw : ∀ a, 0 ≤ weight a)
    (native principal : Fin (n + 1) → A × B → ℂ)
    (hFree : ∀ i, i ≠ σ.symm 0 → ∀ x, native i x = principal i x) :
    let pin := σ.symm 0
    let intact := ‖outerBBFProduct tree bs ws hist sign endpoint C‖
    let cov := ∑ i : Fin tree.toList.length ⊕ Fin (m - tree.toList.length),
      ‖outerBBFFirstChange tree bs ws hist sign endpoint endpoint C C₀ (.inr i)‖
    let defect := ∑ a : A, weight a * ‖native pin (a, 0) - principal pin (a, 0)‖
    let root := ∑ a : A, weight a * ‖principal pin (a, 0)‖
    let free := ∏ j : Fin n, ∑ x : A × B, weight x.1 * ‖principal (σ.symm j.succ) x‖
    (∑ l : (Fin (n + 1) → A) × (Fin n → B),
      (∏ j, weight (l.1 (σ j))) *
        ‖∑ i, outerBBFFirstChange tree bs ws hist sign
          (Fin.append endpoint (fun j => native j (l.1 (σ j), Fin.cons (α := fun _ => B) 0 l.2 (σ j))))
          (Fin.append endpoint (fun j => principal j (l.1 (σ j), Fin.cons (α := fun _ => B) 0 l.2 (σ j))))
          C C₀ i‖) ≤ (intact * defect + cov * root) * free := by
  classical
  intro pin intact cov defect root free
  let mark (j : Fin (n + 1)) (x : A × B) :=
    weight x.1 * if j = pin then ‖native j x - principal j x‖ else ‖principal j x‖
  let normed (j : Fin (n + 1)) (x : A × B) := weight x.1 * ‖principal j x‖
  let args (l : (Fin (n + 1) → A) × (Fin n → B)) (j : Fin (n + 1)) :=
    (l.1 (σ j), Fin.cons (α := fun _ => B) 0 l.2 (σ j))
  have hMark : (∑ l, ∏ j, mark j (args l j)) = defect * free := by
    have h := uvSection_sum_pinnedReceivingProducts σ mark
    have hne (j : Fin n) : σ.symm j.succ ≠ pin :=
      fun he => Fin.succ_ne_zero j (σ.symm.injective he)
    simpa only [args, mark, defect, free, pin, ite_eq_left rfl, ite_true, ite_eq_right (hne _)] using h
  have hNorm : (∑ l, ∏ j, normed j (args l j)) = root * free :=
    uvSection_sum_pinnedReceivingProducts σ normed
  rw [add_mul, mul_assoc intact, mul_assoc cov, ← hMark, ← hNorm, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  let r (j : Fin (n + 1)) := native j (args l j)
  let r₀ (j : Fin (n + 1)) := principal j (args l j)
  let M (i : Fin (n + 1)) := outerFirstChangedFactor r r₀ i
  let T (i : Fin tree.toList.length ⊕ Fin (m - tree.toList.length)) :=
    outerBBFFirstChange tree bs ws hist sign endpoint endpoint C C₀ (.inr i)
  have hT : cov = ∑ i, ‖T i‖ := rfl
  have hSame (i : Fin (n + 1)) (hi : i ≠ pin) : r i = r₀ i := hFree i hi _
  have hSingle : (∑ i, M i) = M pin := by
    apply Finset.sum_eq_single pin
    · exact fun i _ hi => outerFirstChangedFactor_eq_zero_of_eq _ _ _ (hSame i hi)
    · simp
  have hFactor :
      (∑ i, outerBBFFirstChange tree bs ws hist sign
        (Fin.append endpoint r) (Fin.append endpoint r₀) C C₀ i) =
        outerBBFProduct tree bs ws hist sign endpoint C * M pin + (∑ i, T i) * ∏ j, r₀ j := by
    rw [outerBBFFirstChange_sum_append]
    simp_rw [outerBBFFirstChange_receiver_append, outerBBFFirstChange_covariance_append_receivers]
    change (∑ i, _ * M i) + (∑ i, T (.inl i) * _) + (∑ i, T (.inr i) * _) = _
    rw [← Finset.mul_sum, hSingle, ← Finset.sum_mul, ← Finset.sum_mul, add_assoc, ← add_mul,
      ← Fintype.sum_sum_type]
  have hMarkNorm : (∏ j, weight (args l j).1) * ‖M pin‖ = ∏ j, mark j (args l j) := by
    dsimp only [M, outerFirstChangedFactor]
    rw [norm_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = pin
    · simp [mark, r, r₀, hj]
    · simp only [mark, ite_eq_right hj, hSame j hj]
      split <;> rfl
  have hProductNorm : (∏ j, weight (args l j).1) * ‖∏ j, r₀ j‖ =
      ∏ j, normed j (args l j) := by
    rw [norm_prod, ← Finset.prod_mul_distrib]
  change (∏ j, weight (args l j).1) * ‖∑ i, outerBBFFirstChange tree bs ws hist sign
    (Fin.append endpoint r) (Fin.append endpoint r₀) C C₀ i‖ ≤ _
  rw [hFactor]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (Finset.prod_nonneg fun j _ => hw (args l j).1)).trans ?_
  rw [mul_add, norm_mul, norm_mul, mul_left_comm _ ‖outerBBFProduct tree bs ws hist sign endpoint C‖,
    mul_left_comm _ ‖∑ i, T i‖, hMarkNorm, hProductNorm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hT ▸ norm_sum_le _ _)
    (Finset.prod_nonneg fun j _ => mul_nonneg (hw _) (norm_nonneg _)))

/-- On the free chart slots with supported letters, the actual principal limit agrees
with the native receiver after the reciprocal colour normalization. -/
theorem uvSectionS8ShortFreeReceiver_eq_native_of_supported
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0)
    {M a a' κ Ci Cg κ' sc' Ci' Cg' : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (HN : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ' sc' Ci' Cg')
    (ha : 0 < a) (ha' : 0 ≤ a') (hExt : a' ≤ P.C.externalExponent)
    (hrate : 2 * a' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < a')
    (j : FiniteVolumeJetIndex Γ[d.T]) (q : Fin (j.1 + 1))
    (i : Fin (Fintype.card X[d.T])) (c : Fin 2)
    (hLetter : if c = 0 then ∃ (f : Fin 2) (m : Option (Fin 2)),
      j.2.1 q.succ = (jetWhiteLabel f, m.elim JetMultiIndex.zero JetMultiIndex.unit)
      else ∃ f : Fin 2, j.2.1 q.succ = (jetBlackLabel f, JetMultiIndex.zero))
    (u L : ℂ)
    (huW : -(lastModeFourierNormalization d.T * (↑(Fintype.card X[d.T]) : ℂ)⁻¹) =
      u * (torusFirstStepModeGauge d.G.twist * (Real.sqrt P.C.scale : ℂ)⁻¹))
    (huB : -(↑(Fintype.card Q[d.T]) * ((lastModeFourierNormalization d.T)⁻¹ *
      torusFirstStepModeGauge d.G.twist)) = u⁻¹ * (Real.sqrt P.C.scale : ℂ))
    (hL : Tendsto (fun t => uvSectionS8ShortImageReceiver d t j (i, c) q.succ) 𝓕 (𝓝 L)) :
    let O := P.O d.i d.y
    (if c = 0 then u else u⁻¹) * L =
      uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
        (i, c) (j.2.1 q.succ, j.2.2 q) /
        finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist O) (j.2.1 q.succ).1 (j.2.2 q) := by
  intro O
  have hMN : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) O M := by
    rw [uvSection_shortReceiver_setup_eq d]
    exact hM
  fin_cases c
  · change ∃ (f : Fin 2) (m : Option (Fin 2)),
      j.2.1 q.succ = (jetWhiteLabel f, m.elim JetMultiIndex.zero JetMultiIndex.unit) at hLetter
    obtain ⟨f, m, hLetter⟩ := hLetter
    have hProfile := uvSectionS8ShortImageReceiver_white_tendsto d hM H ha ha' hExt
      hrate hsmall hscale hgap j q.succ i f m hLetter
    dsimp only [Fin.cases_succ] at hProfile
    rw [tendsto_nhds_unique hL hProfile, hLetter]
    let S := sourceFastSetup (P.fast d.i) d.y
    let K := (P.K d.i).externalKernel d.y
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel f) (O.shell.p f)
    let R := uvKernelRes (fun x => -uvSectionReducedKernel S O f x)
    let line := uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero
    have hK : Summable (fun z : Pt => ‖K z‖) := by
      apply ((P.K d.i).external_summable d.y).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro z
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
        positivity [P.C.externalExponent_pos]))
    have hTwist : Summable (fun z : Pt => ‖uvKernelTwist phase⁻¹ K z‖) := by
      simpa only [uvKernelTwist, norm_mul,
        show ∀ z : Pt, ‖(phase⁻¹) z‖ = 1 from fun _ => Complex.norm_exp_I_mul_ofReal _, one_mul]
        using hK
    obtain ⟨hRed, hSmall⟩ := uvReducedKernel_neg_l1 hM f
    obtain ⟨hR, _⟩ := uvKernelRes_l1 hRed hSmall (by norm_num : (1 / 2 : ℝ) < 1)
    have hLine : Summable (fun z => ‖line z‖) :=
      (uvSectionPlaneLine_l1_le H f JetMultiIndex.zero JetMultiIndex.zero).1
    exact uvSection_shortWhiteFreeReceiver_eq_native d hr hMN HN i f m (j.2.2 q)
      u huW.symm hK (uvKernelConv_l1 hTwist (uvKernelConv_l1 hR hLine).1).1
  · change ∃ f : Fin 2, j.2.1 q.succ = (jetBlackLabel f, JetMultiIndex.zero) at hLetter
    obtain ⟨f, hLetter⟩ := hLetter
    have hProfile := uvSectionS8ShortImageReceiver_black_tendsto d hM H ha ha' hExt
      hrate hsmall hscale hgap j q.succ i f hLetter
    dsimp only [Fin.cases_succ] at hProfile
    rw [tendsto_nhds_unique hL hProfile, hLetter]
    exact uvSection_shortBlackFreeReceiver_eq_native d hr hMN HN i f (j.2.2 q) u⁻¹ huB.symm

/-- The actual pinned black receiving defect spends the weighted tail of the reduced
resolvent profile at the emitting owner's displacement. -/
theorem uvSectionS8ShortBlackReceiver_rootDefect_le
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0)
    {M κ sc Ci Cg a A : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ sc Ci Cg)
    (ha : 0 ≤ a)
    (j : FiniteVolumeJetIndex Γ[d.T]) (i : Fin (Fintype.card X[d.T])) (f : Fin 2)
    (hLetter : j.2.1 0 = (jetBlackLabel f, JetMultiIndex.zero))
    (u L : ℂ)
    (hu : u * (Real.sqrt P.C.scale : ℂ) =
      -(↑(Fintype.card Q[d.T]) * ((lastModeFourierNormalization d.T)⁻¹ *
        torusFirstStepModeGauge d.G.twist)))
    (hL : Tendsto (fun t => uvSectionS8ShortImageReceiver d t j (i, 1) 0) 𝓕 (𝓝 L)) :
    let O := P.O d.i d.y
    let owner := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel f) (O.shell.p f)
    let K := (P.K d.i).externalKernel d.y
    let R := uvKernelRes (fun x => -uvSectionReducedKernel (sourceFastSetup (P.fast d.i) d.y) O f x)
    let row := uvKernelConv (uvKernelTwist phase⁻¹ K) R
    let w := jetKernelOneStepLineWeight a (s.val / 2)
    momentumNorm (rgIntegerDisplacement owner) ≤ vacuumTreeSystole d.T / 4 →
    Summable (fun x => w x * ‖row x‖) → (∑' x, w x * ‖row x‖) ≤ A →
    ‖uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
        (i, 1) (j.2.1 0, 0) - u * L‖ ≤
      ‖u * (Real.sqrt P.C.scale : ℂ)‖ *
        (A * Real.exp (-a * Real.sqrt ((s.val / 2) *
          (3 * vacuumTreeSystole d.T / (4 * Real.sqrt 2))))) := by
  intro O owner phase K R row w hOwner hSum hMass
  have hPoint := uvSection_shortPrincipalBlackReceiver_tendsto_profile d hM i f 0
  have hRoot (t : Window) : 0 ∈ uvFieldPlanarSectionSites d.sites t.1 := by
    simp [uvFieldPlanarSectionSites]
  have hProfile : Tendsto (fun t => uvSectionS8ShortImageReceiver d t j (i, 1) 0) 𝓕
      (𝓝 ((Real.sqrt P.C.scale : ℂ) * (d.G.flavorTwist O f owner * row (owner - 0)))) := by
    simpa only [uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_zero,
      hLetter, dite_eq_left (hRoot _)] using hPoint
  have hMN : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) O M := by
    rw [uvSection_shortReceiver_setup_eq d]
    exact hM
  have hDefect := uvSection_shortNativeBlackReceiver_rootImage_le d hr hMN H (A := A) ha i f
  rw [uvSection_shortReceiver_setup_eq d] at hDefect
  rw [tendsto_nhds_unique hL hProfile, hLetter, sub_zero, ← mul_assoc, hu]
  exact hDefect hOwner hSum hMass

/-- The actual pinned white receiving defect spends the image tails of both the direct
exterior profile and its compensated convolution. -/
theorem uvSectionS8ShortWhiteReceiver_rootDefect_le
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0)
    {M κ sc Ci Cg κ' sc' Ci' Cg' a A B : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ sc Ci Cg)
    (HN : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ' sc' Ci' Cg')
    (ha : 0 ≤ a)
    (j : FiniteVolumeJetIndex Γ[d.T]) (i : Fin (Fintype.card X[d.T])) (f : Fin 2)
    (m : Option (Fin 2))
    (hLetter : j.2.1 0 = (jetWhiteLabel f, m.elim JetMultiIndex.zero JetMultiIndex.unit))
    (u L : ℂ)
    (hu : u * (torusFirstStepModeGauge d.G.twist * (Real.sqrt P.C.scale : ℂ)⁻¹) =
      -(lastModeFourierNormalization d.T * (↑(Fintype.card X[d.T]) : ℂ)⁻¹))
    (hL : Tendsto (fun t => uvSectionS8ShortImageReceiver d t j (i, 0) 0) 𝓕 (𝓝 L)) :
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let owner := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel f) (O.shell.p f)
    let K := (P.K d.i).externalKernel d.y
    let R := uvKernelRes (fun x => -uvSectionReducedKernel S O f x)
    let row := uvKernelConv (uvKernelTwist phase⁻¹ K)
      (uvKernelConv R (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero))
    let w := jetKernelOneStepLineWeight a (s.val / 2)
    momentumNorm (rgIntegerDisplacement (-owner)) ≤ vacuumTreeSystole d.T / 4 →
    Summable (fun x => w x * ‖K x‖) → (∑' x, w x * ‖K x‖) ≤ A →
    Summable (fun x => w x * ‖row x‖) → (∑' x, w x * ‖row x‖) ≤ B →
    ‖uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
        (i, 0) (j.2.1 0, 0) - u * L‖ ≤
      ‖u * (torusFirstStepModeGauge d.G.twist * (Real.sqrt P.C.scale : ℂ)⁻¹)‖ *
        ((A + ‖lastMode_compensatingJetCoefficient S f m‖ * B) *
          Real.exp (-a * Real.sqrt ((s.val / 2) * (3 * vacuumTreeSystole d.T / (4 * Real.sqrt 2))))) := by
  intro O S owner phase K R row w hOwner hK hA hSum hMass
  let τ := d.G.flavorTwist O f
  let c := lastMode_compensatingJetCoefficient S f m
  have hPoint := uvSection_shortPrincipalWhiteReceiver_tendsto_profile d hM H i f m 0
  have hRoot (t : Window) : 0 ∈ uvFieldPlanarSectionSites d.sites t.1 := by
    simp [uvFieldPlanarSectionSites]
  have hProfile : Tendsto (fun t => uvSectionS8ShortImageReceiver d t j (i, 0) 0) 𝓕
      (𝓝 ((torusFirstStepModeGauge d.G.twist * (Real.sqrt P.C.scale : ℂ)⁻¹) *
        ((τ⁻¹) owner * ((if m = none then uvKernelTwist phase⁻¹ K (-owner) else 0) -
          c * row (-owner))))) := by
    simpa only [uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_zero,
      hLetter, dite_eq_left (hRoot _), zero_sub] using hPoint
  have hMN : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) O M := by
    rw [uvSection_shortReceiver_setup_eq d]
    exact hM
  have hDefect := uvSection_shortNativeWhiteReceiver_rootImage_le d hr hMN HN (A := A) (B := B) ha i f m
  rw [uvSection_shortReceiver_setup_eq d] at hDefect
  have hPhase : τ * phase⁻¹ = (torusFirstStepOrientationCharacter d.G.twist)⁻¹ := by
    change (phase * (torusFirstStepOrientationCharacter d.G.twist)⁻¹) * phase⁻¹ = _
    rw [mul_comm phase _, mul_assoc, mul_inv_cancel, mul_one]
  have hProfileEq :
      (τ⁻¹) owner * ((if m = none then uvKernelTwist phase⁻¹ K (-owner) else 0) -
          c * row (-owner)) =
        (if m = none then (torusFirstStepOrientationCharacter d.G.twist)⁻¹ (-owner) *
          K (-owner) else 0) - c * (τ (-owner) * row (-owner)) := by
    rw [AddChar.inv_apply, mul_sub]
    rw [show τ (-owner) * (c * row (-owner)) = c * (τ (-owner) * row (-owner)) by ring]
    congr 1
    split_ifs
    · rw [uvKernelTwist, ← mul_assoc, ← AddChar.mul_apply, hPhase]
    · rw [mul_zero]
  rw [tendsto_nhds_unique hL hProfile, hLetter, ← mul_assoc, hu, hProfileEq]
  exact hDefect hOwner hK hA hSum hMass

private theorem uvSectionS8ShortEmitter_eventually_mem
    (d : UVSectionS8PhysicalDatum F P β) (p : Fin (Fintype.card X[d.T]) × Fin 2) :
    ∀ᶠ t : Window in 𝓕,
      (if p.2 = 0 then blackVertex else whiteVertex)
        (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p.1)) ∈ uvSectionS8WindowPatch t := by
  let e := (if p.2 = 0 then blackVertex else whiteVertex)
    (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p.1))
  filter_upwards [(eventually_ge_atTop ({firstTreePatchVertexEquiv e} : Finset HexVertex)).prod_inr
    (atTop : Filter ℕ)] with t ht
  exact Finset.mem_image.mpr ⟨firstTreePatchVertexEquiv e, ht (Finset.mem_singleton_self _),
    Equiv.symm_apply_apply _ _⟩

/-- The free chart sum of the gauge-normalized limiting receiver is bounded
by the physical section's weighted row budget. -/
theorem uvSectionS8ShortFreeReceiver_mass_of_rate
    (d : UVSectionS8PhysicalDatum F P β)
    {a a' κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hExt : a' ≤ P.C.externalExponent)
    (hrate : 2 * a' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < a')
    (p : Fin (Fintype.card X[d.T]) × Fin 2)
    (j : JetLeg → Q[d.T] → FiniteVolumeJetIndex Γ[d.T])
    (l : ∀ α x, Fin ((j α x).1 + 1))
    (hLabel : ∀ α x, (j α x).2.1 (l α x).succ = α)
    (hPosition : ∀ α x, (j α x).2.2 (l α x) = x)
    (R : JetLeg → Q[d.T] → ℂ)
    (hR : ∀ α x, Tendsto (fun t =>
      uvSectionS8ShortImageReceiver d t (j α x) p (l α x).succ) 𝓕 (𝓝 (R α x))) :
    let u : ℂ := Real.sqrt P.C.scale
    let gauge := if p.2 = 0 then u else u⁻¹
    (∑ α : JetLeg, ∑ x : Q[d.T], (s.val / 2) ^ α.2.order * ‖gauge * R α x‖) ≤
      2 * Fintype.card JetLeg * P.C.externalMass := by
  classical
  intro u gauge
  have hLim :
      Tendsto (fun t : Window => ∑ α : JetLeg, ∑ x : Q[d.T],
        (s.val / 2) ^ α.2.order *
          ‖gauge * uvSectionS8ShortImageReceiver d t (j α x) p (l α x).succ‖) 𝓕
        (𝓝 (∑ α : JetLeg, ∑ x : Q[d.T], (s.val / 2) ^ α.2.order * ‖gauge * R α x‖)) := by
    apply tendsto_finsetSum
    intro α _
    apply tendsto_finsetSum
    intro x _
    exact tendsto_const_nhds.mul ((hR α x).const_mul gauge).norm
  apply le_of_tendsto hLim
  filter_upwards [uvSectionS8ShortEmitter_eventually_mem d p] with t ht
  let V := uvFieldPlanarSectionSites d.sites t.1
  let row (z : JetLeg × V) :=
    ‖uvSectionS8PrincipalGaugedMatrixReceiver d t p z‖ * (s.val / 2) ^ z.1.2.order
  have hBound := (uvSectionS8PrincipalGaugedMatrixReceiver_mass_of_rate
    d t H ha ha' hExt hrate hsmall hscale hgap).1 p
  refine le_trans (b := ∑ z, row z) ?_ ?_
  · rw [← uvFieldTailImage_sum_jetColumn V row]
    refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun x _ => ?_
    let term (q : Q[d.T]) (v : UVFieldTailImage V q) :=
      finiteVolumeBBFGridRowPhase Γ[d.T]
        (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))) α.1 v.val *
        (uvSectionS8PrincipalMatrixData d t).2 p
          (α, ⟨infraredTorusImageEquiv Γ[d.T] (q, v.val), v.property⟩)
    let column (q : Q[d.T]) := ∑ v, term q v
    have hRead : uvSectionS8ShortImageReceiver d t (j α x) p (l α x).succ =
        column ((j α x).2.2 (l α x)) := by
      simp only [uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_succ,
        hLabel, column, term]
      rfl
    rw [hRead, hPosition]
    change (s.val / 2) ^ α.2.order * ‖gauge * ∑ v, term x v‖ ≤ _
    rw [Finset.mul_sum]
    calc
      _ ≤ (s.val / 2) ^ α.2.order * ∑ v, ‖gauge * term x v‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (half_pos s.property).le _)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        have hPhase := finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ[d.T]
          (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))).shell.p
          (torusFirstStepOrientationCharacter d.G.twist)⁻¹
          (fun γ => by simp [torusFirstStepOrientationCharacter_norm]) α.1 v.val
        change ‖finiteVolumeBBFGridRowPhase Γ[d.T]
          (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
          α.1 v.val‖ = 1 at hPhase
        simp only [term, norm_mul, hPhase, one_mul, row, uvSectionS8PrincipalGaugedMatrixReceiver,
          ht, ite_true, gauge, u]
        exact mul_comm _ _
  · refine (Finset.sum_le_sum fun z _ => ?_).trans hBound
    apply le_mul_of_one_le_right
    · exact mul_nonneg (norm_nonneg _) (pow_nonneg (half_pos s.property).le _)
    · exact Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))

/-- The plane lift followed by the finite receiving inverse vanishes on unsupported
letters for both colours, on the eventual owner patches. -/
theorem uvSectionS8ShortPrincipalReceiver_eventually_zero_of_unsupported
    (d : UVSectionS8PhysicalDatum F P β) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (p : Fin (Fintype.card X[d.T]) × Fin 2) (a : JetLeg)
    (ha : if p.2 = 0 then ∀ f : Fin 2, ∀ m : Option (Fin 2),
      a ≠ (jetWhiteLabel f, m.elim JetMultiIndex.zero JetMultiIndex.unit)
      else ∀ f : Fin 2, a ≠ (jetBlackLabel f, JetMultiIndex.zero)) :
    ∀ᶠ t : Window in 𝓕, ∀ x : uvFieldPlanarSectionSites d.sites t.1,
      (uvSectionS8PrincipalMatrixData d t).2 p (a, x) = 0 := by
  classical
  filter_upwards [uvSectionS8PrincipalReceiver_eventually_eq_colourConvolution d p] with t ht x
  rw [ht (a, x)]
  dsimp only [Prod.fst, Prod.snd]
  split_ifs with hColour hc
  · let V := uvFieldPlanarSectionSites d.sites t.1
    let ix := (Fintype.equivFin (JetLeg × V)).symm
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator S V ix
    let owner := torusFirstStepModeCoordinates
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p.1))
    let A (z : V) := (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K d.i).externalKernel d.y (z.val - owner)
    have hrow := (uvSection_shortReceiverBlocks S O M hM V ix).2.2
    have hprod := uvSection_exteriorLift_mul_apply V ix O.shell.p 1
      (fun _ => A) ((1 + J.transpose * C).transpose)⁻¹ (ix.symm (a, x))
    have haW := ite_eq_left hc ▸ ha
    apply mul_eq_zero.mpr
    right
    refine hprod.trans ?_
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun z _ => ?_
    have hg : vacuumPlanarSpatial_flavorColor (g, 1) = jetWhiteLabel g := by fin_cases g <;> rfl
    simp only [hg, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
    rw [hrow _ _ (fun f m y h => haW f m (congrArg Prod.fst (ix.symm.injective h))),
      ite_eq_right, mul_zero]
    exact fun h => haW g none (congrArg Prod.fst (ix.symm.injective h))
  · let V := uvFieldPlanarSectionSites d.sites t.1
    let ix := (Fintype.equivFin (JetLeg × V)).symm
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator S V ix
    let owner := torusFirstStepModeCoordinates
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p.1))
    let A (z : V) := (Real.sqrt P.C.scale : ℂ) * (P.K d.i).externalKernel d.y (owner - z.val)
    have hrow := (uvSection_shortReceiverBlocks S O M hM V ix).2.1
    have hprod := uvSection_exteriorLift_mul_apply V ix O.shell.p 0
      (fun _ => A) (1 + C * J.transpose)⁻¹ (ix.symm (a, x))
    have haB := ite_eq_right hc ▸ ha
    apply mul_eq_zero.mpr
    right
    refine hprod.trans ?_
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun z _ => ?_
    have hg : vacuumPlanarSpatial_flavorColor (g, 0) = jetBlackLabel g := by fin_cases g <;> rfl
    simp only [hg]
    have hne (f : Fin 2) (y : V) :
        ix.symm (a, x) ≠ ix.symm ((jetBlackLabel f, JetMultiIndex.zero), y) :=
      fun h => haB f (congrArg Prod.fst (ix.symm.injective h))
    exact mul_eq_zero.mpr (Or.inr (hrow g z (ix.symm (a, x)) hne))
  · rfl

/-- Unsupported letters give zero at the pin and in every free image sum of the actual
principal receiver. -/
theorem uvSectionS8ShortImageReceiver_tendsto_zero_of_unsupported
    (d : UVSectionS8PhysicalDatum F P β) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (p : Fin (Fintype.card X[d.T]) × Fin 2)
    (j : FiniteVolumeJetIndex Γ[d.T]) (q : Fin (j.1 + 2))
    (ha : if p.2 = 0 then ∀ f : Fin 2, ∀ m : Option (Fin 2),
      j.2.1 q ≠ (jetWhiteLabel f, m.elim JetMultiIndex.zero JetMultiIndex.unit)
      else ∀ f : Fin 2, j.2.1 q ≠ (jetBlackLabel f, JetMultiIndex.zero)) :
    Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p q) 𝓕 (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [uvSectionS8ShortPrincipalReceiver_eventually_zero_of_unsupported d hM p
    (j.2.1 q) ha] with t ht
  cases q using Fin.cases with
  | zero => simp only [uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_zero, ht]
  | succ l =>
      simp only [uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_succ, ht,
        mul_zero, Finset.sum_const_zero]

/-- The limits of the actual short receiver depend only on the letter and its
local chart position. The distinguished pin keeps its own plane limit. -/
theorem uvSectionS8ShortImageReceiver_exists_slotLimits_of_rate
    (d : UVSectionS8PhysicalDatum F P β) {M a a' κ Ci Cg : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (ha : 0 < a) (ha' : 0 ≤ a') (hExt : a' ≤ P.C.externalExponent)
    (hrate : 2 * a' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < a') :
    ∃ (root : (Fin (Fintype.card X[d.T]) × Fin 2) → JetLeg → ℂ)
      (free : (Fin (Fintype.card X[d.T]) × Fin 2) → JetLeg → Q[d.T] → ℂ),
      ∀ (j : FiniteVolumeJetIndex Γ[d.T]) (p : Fin (Fintype.card X[d.T]) × Fin 2)
        (q : Fin (j.1 + 2)),
        Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p q) 𝓕
          (𝓝 (Fin.cases (root p (j.2.1 0)) (fun l => free p (j.2.1 l.succ) (j.2.2 l)) q)) := by
  obtain ⟨R, hR⟩ := uvSectionS8ShortImageReceiver_exists_limit_of_rate d hM H ha ha' hExt
    hrate hsmall hscale hgap
  let j₀ (α : JetLeg) (x : Q[d.T]) : FiniteVolumeJetIndex Γ[d.T] :=
    ⟨0, fun _ => α, fun _ => x⟩
  refine ⟨fun p α => R (j₀ α 0) p 0, fun p α x => R (j₀ α x) p (0 : Fin 1).succ, ?_⟩
  intro j p q
  cases q using Fin.cases with
  | zero =>
      have h := hR (j₀ (j.2.1 0) 0) p 0
      simpa only [j₀, uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_zero,
        Fin.cases_zero] using h
  | succ l =>
      have h := hR (j₀ (j.2.1 l.succ) (j.2.2 l)) p (0 : Fin 1).succ
      simpa only [j₀, uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_succ,
        Fin.cases_succ] using h

/-- The entire free chart column agrees with the native receiver after the
reciprocal colour normalization and the native chart leg gauge. -/
theorem uvSectionS8ShortFreeReceiver_eq_native
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0)
    {M a a' κ Ci Cg κ' sc' Ci' Cg' : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (HN : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ' sc' Ci' Cg')
    (ha : 0 < a) (ha' : 0 ≤ a') (hExt : a' ≤ P.C.externalExponent)
    (hrate : 2 * a' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < a')
    (j : FiniteVolumeJetIndex Γ[d.T]) (q : Fin (j.1 + 1))
    (p : Fin (Fintype.card X[d.T]) × Fin 2) (u L : ℂ)
    (huW : -(lastModeFourierNormalization d.T * (↑(Fintype.card X[d.T]) : ℂ)⁻¹) =
      u * (torusFirstStepModeGauge d.G.twist * (Real.sqrt P.C.scale : ℂ)⁻¹))
    (huB : -(↑(Fintype.card Q[d.T]) * ((lastModeFourierNormalization d.T)⁻¹ *
      torusFirstStepModeGauge d.G.twist)) = u⁻¹ * (Real.sqrt P.C.scale : ℂ))
    (hL : Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p q.succ) 𝓕 (𝓝 L)) :
    let O := P.O d.i d.y
    (if p.2 = 0 then u else u⁻¹) * L =
      uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
        p (j.2.1 q.succ, j.2.2 q) /
        finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist O) (j.2.1 q.succ).1 (j.2.2 q) := by
  intro O
  by_cases hLetter : if p.2 = 0 then ∃ (f : Fin 2) (m : Option (Fin 2)),
      j.2.1 q.succ = (jetWhiteLabel f, m.elim JetMultiIndex.zero JetMultiIndex.unit)
      else ∃ f : Fin 2, j.2.1 q.succ = (jetBlackLabel f, JetMultiIndex.zero)
  · exact uvSectionS8ShortFreeReceiver_eq_native_of_supported d hr hM H HN ha ha' hExt
      hrate hsmall hscale hgap j q p.1 p.2 hLetter u L huW huB hL
  · have hOff : if p.2 = 0 then ∀ f : Fin 2, ∀ m : Option (Fin 2),
        j.2.1 q.succ ≠ (jetWhiteLabel f, m.elim JetMultiIndex.zero JetMultiIndex.unit)
        else ∀ f : Fin 2, j.2.1 q.succ ≠ (jetBlackLabel f, JetMultiIndex.zero) := by
      split_ifs at hLetter ⊢ <;> push Not at hLetter <;> exact hLetter
    have hMN : VacuumPlanarMemberInverseReserves
        (sourceFastSetup d.frame.family d.frame.member) O M := by
      rw [uvSection_shortReceiver_setup_eq d]
      exact hM
    have hNative := uvSection_shortNativeReceiver_eq_zero_of_unsupported d.G d.frame O
      hMN HN d.nativeIx (P.cut d.i) hr p.1 p.2 (j.2.1 q.succ) (j.2.2 q) hOff
    have hZero := uvSectionS8ShortImageReceiver_tendsto_zero_of_unsupported d hM p j q.succ hOff
    rw [tendsto_nhds_unique hL hZero, hNative, mul_zero, zero_div]

/-- The sum of the actual principal root letters preserves the spatial
weight at the emitting owner. -/
theorem uvSectionS8ShortRootReceiver_mass_of_rate
    (d : UVSectionS8PhysicalDatum F P β)
    {a a' κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hExt : a' ≤ P.C.externalExponent)
    (hrate : 2 * a' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < a')
    (p : Fin (Fintype.card X[d.T]) × Fin 2)
    (j : JetLeg → FiniteVolumeJetIndex Γ[d.T])
    (hLabel : ∀ α, (j α).2.1 0 = α)
    (R : JetLeg → ℂ)
    (hR : ∀ α, Tendsto (fun t => uvSectionS8ShortImageReceiver d t (j α) p 0) 𝓕 (𝓝 (R α))) :
    let u : ℂ := Real.sqrt P.C.scale
    let gauge := if p.2 = 0 then u else u⁻¹
    let length := uvFieldPrincipalOutgoingLength (uvSectionOwners d.T 0) p 0
    (∑ α : JetLeg, ‖gauge * R α‖ * (s.val / 2) ^ α.2.order *
      Real.exp (a * Real.sqrt ((s.val / 2) * length))) ≤
      2 * Fintype.card JetLeg * P.C.externalMass := by
  classical
  intro u gauge length
  have hLim :
      Tendsto (fun t : Window => ∑ α : JetLeg,
        ‖gauge * uvSectionS8ShortImageReceiver d t (j α) p 0‖ * (s.val / 2) ^ α.2.order *
          Real.exp (a * Real.sqrt ((s.val / 2) * length))) 𝓕
        (𝓝 (∑ α : JetLeg, ‖gauge * R α‖ * (s.val / 2) ^ α.2.order *
          Real.exp (a * Real.sqrt ((s.val / 2) * length)))) := by
    apply tendsto_finsetSum
    intro α _
    exact (((hR α).const_mul gauge).norm.mul_const _).mul_const _
  apply le_of_tendsto hLim
  filter_upwards [uvSectionS8ShortEmitter_eventually_mem d p] with t ht
  let V := uvFieldPlanarSectionSites d.sites t.1
  let root : V := ⟨0, by simp [V, uvFieldPlanarSectionSites]⟩
  let row (z : JetLeg × V) :=
    ‖uvSectionS8PrincipalGaugedMatrixReceiver d t p z‖ * (s.val / 2) ^ z.1.2.order *
      Real.exp (a * Real.sqrt ((s.val / 2) * uvFieldPrincipalOutgoingLength (uvSectionOwners d.T 0) p z.2))
  have hBound := (uvSectionS8PrincipalGaugedMatrixReceiver_mass_of_rate
    d t H ha ha' hExt hrate hsmall hscale hgap).1 p
  have hSub : (∑ α : JetLeg, row (α, root)) ≤ ∑ z, row z := by
    have hf : Function.Injective (fun α : JetLeg => (α, root)) := fun _ _ h => congrArg Prod.fst h
    rw [← Finset.sum_image hf.injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro z _ _
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (half_pos s.property).le _))
      (Real.exp_nonneg _)
  refine (le_of_eq ?_).trans (hSub.trans hBound)
  apply Finset.sum_congr rfl
  intro α _
  simp only [uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_zero,
    hLabel, row, root, uvSectionS8PrincipalGaugedMatrixReceiver, ht, ite_true, gauge, u, length]

private theorem uvSection_pinnedProduct_difference
    {n D : ℕ} (e : n + 1 = D) (σ : Equiv.Perm (Fin (n + 1)))
    (b b₀ : ℂ) (r r₀ : Fin D → ℂ) :
    let pin := Fin.cast e (σ.symm 0)
    (∀ l, l ≠ pin → r l = r₀ l) →
    b * (∏ l, r l) - b₀ * (∏ l, r₀ l) =
      (b * (r pin - r₀ pin) + (b - b₀) * r₀ pin) *
        ∏ q : Fin n, r₀ (Fin.cast e (σ.symm q.succ)) := by
  classical
  intro pin hFree
  have hProd : (∏ l ∈ Finset.univ.erase pin, r l) = ∏ l ∈ Finset.univ.erase pin, r₀ l := by
    apply Finset.prod_congr rfl
    exact fun l hl => hFree l (Finset.mem_erase.mp hl).1
  let v (l : Fin D) := if l = pin then 1 else r₀ l
  have hErase : (∏ l, v l) = ∏ l ∈ Finset.univ.erase pin, r₀ l := by
    rw [← Finset.mul_prod_erase _ v (Finset.mem_univ pin)]
    simp only [v, ite_eq_left rfl, one_mul]
    exact Finset.prod_congr rfl fun l hl => ite_eq_right (Finset.mem_erase.mp hl).1
  have hChartProd : (∏ l ∈ Finset.univ.erase pin, r₀ l) =
      ∏ q : Fin n, r₀ (Fin.cast e (σ.symm q.succ)) := by
    rw [← hErase, ← Equiv.prod_comp (σ.symm.trans (finCongr e)) v, Fin.prod_univ_succ]
    have hne (q : Fin n) : Fin.cast e (σ.symm q.succ) ≠ pin := by
      intro hz
      exact Fin.succ_ne_zero q (σ.symm.injective ((finCongr e).injective hz))
    simp only [Equiv.trans_apply, finCongr_apply, pin, v, ite_eq_left rfl,
      ite_eq_right (hne _), one_mul]
  rw [← Finset.mul_prod_erase _ r (Finset.mem_univ pin),
    ← Finset.mul_prod_erase _ r₀ (Finset.mem_univ pin), hProd, hChartProd]
  ring

/-- With the free receivers matched on a chart word, the limiting history
has one receiving defect at its actual inverse pin. Both primitive factors
use the original endpoints, allocated choice, forest and contraction history. -/
theorem uvSectionS8ShortHistoryChangesAt_eq_pinnedProduct_of_gauged_free_eq
    (d : UVSectionS8PhysicalDatum F P β) (j : FiniteVolumeJetIndex Γ[d.T])
    {k : ℕ} (h : UVNativeFieldHistory d.T k) (σ : Equiv.Perm (Fin (j.1 + 2)))
    (e : j.1 + 2 = physicalT3OuterEmittedDegree h.val)
    (C₀ : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ)
    (R : (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    let O := P.O d.i d.y
    let shellChart := physicalNativeShellChart (movingNativeChart O)
    let C := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i)
      d.receivingRadius d.G.sites 0
    let x : Fin (j.1 + 2) → Q[d.T] := Fin.cons 0 j.2.2
    let gauge : Fin (j.1 + 2) → ℂ := Fin.cons 1 (fun i =>
      finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist shellChart) (j.2.1 i.succ).1 (j.2.2 i))
    let native (p : Fin (Fintype.card X[d.T]) × Fin 2) (i : Fin (j.1 + 2)) :=
      (if p.2 = 0 then v else v⁻¹) *
        (uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p
          (j.2.1 i, x i) / gauge i)
    let principal (p : Fin (Fintype.card X[d.T]) × Fin 2) (i : Fin (j.1 + 2)) :=
      (if p.2 = 0 then u else u⁻¹) * R p i
    let r (l : Fin (physicalT3OuterEmittedDegree h.val)) :=
      native (physicalT3OuterEmittingLabel h.val l) (σ (Fin.cast e.symm l))
    let r₀ (l : Fin (physicalT3OuterEmittedDegree h.val)) :=
      principal (physicalT3OuterEmittingLabel h.val l) (σ (Fin.cast e.symm l))
    let pin := Fin.cast e (σ.symm 0)
    let B (C' : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ) :=
      physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist C'
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    (∀ p (q : Fin (j.1 + 1)), native p q.succ = principal p q.succ) →
    uvSectionS8ShortHistoryChangesAt d j h σ C₀ R =
      (B C * (r pin - r₀ pin) + (B C - B C₀) * r₀ pin) *
        ∏ q : Fin (j.1 + 1), r₀ (Fin.cast e (σ.symm q.succ)) := by
  classical
  intro O shellChart C x gauge native principal r r₀ pin B hFree
  let receive (p : Fin (Fintype.card X[d.T]) × Fin 2) (i : Fin (j.1 + 2)) :=
    uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p
      (j.2.1 i, x i) / gauge i
  change uvFieldPrincipalHistoryFirstChanges F β d.ξ d.hT (P.cut d.i) d.G.twist C C₀ receive R h (⇑σ) = _
  refine (uvFieldPrincipalHistoryFirstChanges_eq_of_receiverGauges F β d.ξ d.hT
    (P.cut d.i) d.G.twist C C₀ receive R hv hu h (⇑σ)).symm.trans ?_
  have hDiff := uvFieldPrincipalHistoryRows_sub_eq_firstChanges F β d.ξ d.hT
    (P.cut d.i) d.G.twist C C₀ native principal h (⇑σ)
  refine hDiff.symm.trans ?_
  have hNativeRow : uvFieldPrincipalHistoryRow F β d.ξ d.hT (P.cut d.i) d.G.twist C
      native h (⇑σ) = B C * ∏ l, r l := by
    simp only [uvFieldPrincipalHistoryRow, dite_eq_left e]
    rfl
  have hPrincipalRow : uvFieldPrincipalHistoryRow F β d.ξ d.hT (P.cut d.i) d.G.twist C₀
      principal h (⇑σ) = B C₀ * ∏ l, r₀ l := by
    simp only [uvFieldPrincipalHistoryRow, dite_eq_left e]
    rfl
  refine (congrArg₂ (· - ·) hNativeRow hPrincipalRow).trans ?_
  apply uvSection_pinnedProduct_difference e σ
  intro l hl
  let i := σ (Fin.cast e.symm l)
  have hne : i ≠ 0 := by
    intro hz
    have hRev : Fin.cast e.symm l = σ.symm 0 := by
      simpa only [i, Equiv.symm_apply_apply] using congrArg σ.symm hz
    apply hl
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using congrArg (Fin.cast e) hRev
  change native (physicalT3OuterEmittingLabel h.val l) i =
    principal (physicalT3OuterEmittingLabel h.val l) i
  have hSucc : ∃ q : Fin (j.1 + 1), i = q.succ :=
    ⟨i.pred hne, (Fin.succ_pred i hne).symm⟩
  obtain ⟨q, hq⟩ := hSucc
  rw [hq]
  exact hFree (physicalT3OuterEmittingLabel h.val l) q

/-- With the free receivers matched on a chart word, the limiting history
has one receiving defect at its actual inverse pin. Both primitive factors
use the original endpoints, allocated choice, forest and contraction history. -/
theorem uvSectionS8ShortHistoryChangesAt_eq_pinnedProduct_of_free_eq
    (d : UVSectionS8PhysicalDatum F P β) (j : FiniteVolumeJetIndex Γ[d.T])
    {k : ℕ} (h : UVNativeFieldHistory d.T k) (σ : Equiv.Perm (Fin (j.1 + 2)))
    (e : j.1 + 2 = physicalT3OuterEmittedDegree h.val)
    (C₀ : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ)
    (R : (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
    {u : ℂ} (hu : u ≠ 0) :
    let O := P.O d.i d.y
    let shellChart := physicalNativeShellChart (movingNativeChart O)
    let C := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i)
      d.receivingRadius d.G.sites 0
    let x : Fin (j.1 + 2) → Q[d.T] := Fin.cons 0 j.2.2
    let gauge : Fin (j.1 + 2) → ℂ := Fin.cons 1 (fun i =>
      finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist shellChart) (j.2.1 i.succ).1 (j.2.2 i))
    let native (p : Fin (Fintype.card X[d.T]) × Fin 2) (i : Fin (j.1 + 2)) :=
      uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p
        (j.2.1 i, x i) / gauge i
    let principal (p : Fin (Fintype.card X[d.T]) × Fin 2) (i : Fin (j.1 + 2)) :=
      (if p.2 = 0 then u else u⁻¹) * R p i
    let r (l : Fin (physicalT3OuterEmittedDegree h.val)) :=
      native (physicalT3OuterEmittingLabel h.val l) (σ (Fin.cast e.symm l))
    let r₀ (l : Fin (physicalT3OuterEmittedDegree h.val)) :=
      principal (physicalT3OuterEmittingLabel h.val l) (σ (Fin.cast e.symm l))
    let pin := Fin.cast e (σ.symm 0)
    let B (C' : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ) :=
      physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist C'
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    (∀ p (q : Fin (j.1 + 1)), native p q.succ = principal p q.succ) →
    uvSectionS8ShortHistoryChangesAt d j h σ C₀ R =
      (B C * (r pin - r₀ pin) + (B C - B C₀) * r₀ pin) *
        ∏ q : Fin (j.1 + 1), r₀ (Fin.cast e (σ.symm q.succ)) := by
  simpa only [inv_one, ite_self, one_mul] using
    uvSectionS8ShortHistoryChangesAt_eq_pinnedProduct_of_gauged_free_eq d j h σ e C₀ R hu one_ne_zero

/-- The covariance in the limiting short permutation is the zero-period image
on the very same physical frame used for its native covariance. -/
theorem uvSectionS8ShortPermutationMass_tendsto_zeroImage
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (R : (j : FiniteVolumeJetIndex Γ[d.T]) →
      (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
    (hR : ∀ j p q, Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p q) 𝓕
      (𝓝 (R j p q)))
    {k : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (z.2.val.degree - 2 + 2))) :
    let owner := uvSectionOwners d.T 0 ∘ rgBerezinCoordinateIndex d.T
    let C₀ : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ := fun p q =>
      physicalVacuumNativeSiteImage d.frame (P.O d.i d.y) 0 (owner p) (owner q) 0
    Tendsto (fun t => uvSectionS8ShortPermutationMass d κ ρ t z σ) 𝓕
      (𝓝 (uvSectionS8ShortPermutationLimitMass d κ ρ C₀ R z σ)) := by
  intro owner C₀
  have hRow (x : Pt) : physicalVacuumNativeLatticeRow d.frame.family d.frame.member
      (P.O d.i d.y) 0 x = physicalVacuumNativeLatticeRow (P.fast d.i) d.y (P.O d.i d.y) 0 x := by
    have hTransport (A B : DressedDispersionSourceFastFamily) (h : A = B)
        (u : DressedSourceParameter A.s₀.val A.bStar) (v : DressedSourceParameter B.s₀.val B.bStar)
        (hv : Eq.mp (congrArg (fun f : DressedDispersionSourceFastFamily =>
          DressedSourceParameter f.s₀.val f.bStar) h) u = v) :
        physicalVacuumNativeLatticeRow A u (P.O d.i d.y) 0 x =
          physicalVacuumNativeLatticeRow B v (P.O d.i d.y) 0 x := by
      subst B
      subst v
      rfl
    exact hTransport d.frame.family (P.fast d.i) d.hFrameFamily d.frame.member d.y d.hFrameMember
  have hCov : C₀ = fun p q =>
      torusFirstTreesWhiteSiteGauge d.G.twist (owner p) *
        physicalVacuumNativeLatticeRow (P.fast d.i) d.y (P.O d.i d.y) 0
          (torusFirstStepModeCoordinates (owner p) - torusFirstStepModeCoordinates (owner q)) *
        torusFirstTreesBlackSiteGauge d.G.twist (owner q) := by
    funext p q
    change physicalVacuumNativeSiteImage d.frame (P.O d.i d.y) 0 (owner p) (owner q) 0 = _
    rw [physicalVacuumNativeSiteImage_zero_eq, hRow, mul_right_comm]
  rw [hCov]
  exact uvSectionS8ShortPermutationMass_tendsto_of_imageReceiver d κ ρ hM₀ hM R hR z σ

/-- At zero chart exponent, the short permutation is bounded by the intact
allocation times the receiving defect and the allocation difference times the
root receiver. Each term uses the same product of free receiver masses. -/
theorem uvSectionS8ShortPermutationLimitMass_le_receiverSums
    (d : UVSectionS8PhysicalDatum F P β) {ρ : ℝ} (hρ : 0 < ρ)
    (C₀ : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ)
    (R : (j : FiniteVolumeJetIndex Γ[d.T]) →
      (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
    {k : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (z.2.val.degree - 2 + 2))) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (root : (Fin (Fintype.card X[d.T]) × Fin 2) → JetLeg → ℂ)
    (free : (Fin (Fintype.card X[d.T]) × Fin 2) → JetLeg → Q[d.T] → ℂ) :
    let n := z.2.val.degree - 2
    let h := uvSmallTupleToField z
    let O := P.O d.i d.y
    let shellChart := physicalNativeShellChart (movingNativeChart O)
    let C := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i)
      d.receivingRadius d.G.sites 0
    let B (C' : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ) :=
      physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist C'
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    let weight (α : JetLeg) := (s.val / 2) ^ α.2.order
    let atRoot (p : Fin (Fintype.card X[d.T]) × Fin 2) (α : JetLeg) :=
      (if p.2 = 0 then v else v⁻¹) *
        uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p (α, 0)
    let short := (uvSectionFieldLength F d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4))
    (∀ (j : FiniteVolumeJetIndex Γ[d.T]) p,
      (if p.2 = 0 then u else u⁻¹) * R j p 0 = root p (j.2.1 0)) →
    (∀ (j : FiniteVolumeJetIndex Γ[d.T]) p (q : Fin (j.1 + 1)),
      (if p.2 = 0 then u else u⁻¹) * R j p q.succ = free p (j.2.1 q.succ) (j.2.2 q)) →
    (∀ p α x, (if p.2 = 0 then v else v⁻¹) *
      (uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i)
        d.receivingRadius p (α, x) /
          finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist shellChart) α.1 x) = free p α x) →
    (e : n + 2 = physicalT3OuterEmittedDegree h.val) →
    let p (i : Fin (n + 2)) := physicalT3OuterEmittingLabel h.val (Fin.cast e (σ.symm i))
    let defect := ∑ α : JetLeg, weight α * ‖atRoot (p 0) α - root (p 0) α‖
    let pinned := ∑ α : JetLeg, weight α * ‖root (p 0) α‖
    let columns := ∏ q : Fin (n + 1),
      ∑ x : JetLeg × Q[d.T], weight x.1 * ‖free (p q.succ) x.1 x.2‖
    (s.val / 2) ^ 2 * ((n + 2).factorial : ℝ) *
        uvSectionS8ShortPermutationLimitMass d 0 ρ C₀ R z σ ≤
      if short then (ρ * Real.sqrt (s.val / 2)) ^ (n + 2) *
        ((‖B C‖ * defect + ‖B C - B C₀‖ * pinned) * columns) else 0 := by
  classical
  intro n h O shellChart C B weight atRoot short hRoot hColumn hNative e p defect pinned columns
  rw [uvSectionS8ShortPermutationLimitMass_mul_factorial_scale_sq]
  simp only [zero_mul, Real.exp_zero, mul_one]
  change (ρ * Real.sqrt (s.val / 2)) ^ (n + 2) *
    (∑ a : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Q[d.T]),
      (s.val / 2) ^ jetWordOrder a.1 *
        if short then ‖uvSectionS8ShortHistoryChangesAt d ⟨n, a⟩ h σ C₀ (R ⟨n, a⟩)‖
        else 0) ≤ _
  cases hs : short
  · simp
  simp only [ite_true]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let rootDefect (α : JetLeg) := weight α * ‖atRoot (p 0) α - root (p 0) α‖
  let rootMass (α : JetLeg) := weight α * ‖root (p 0) α‖
  let col (q : Fin (n + 1)) (x : JetLeg × Q[d.T]) :=
    weight x.1 * ‖free (p q.succ) x.1 x.2‖
  let f (g : JetLeg → ℝ) (a : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Q[d.T])) :=
    g (a.1 0) * ∏ q : Fin (n + 1), col q (a.1 q.succ, a.2 q)
  have hSum (g : JetLeg → ℝ) : (∑ a, f g a) = (∑ α, g α) * columns := by
    let w (i : Fin (n + 2)) : JetLeg × Q[d.T] → ℝ :=
      Fin.cases (fun x => g x.1) col i
    simpa only [f, w, columns, Equiv.refl_apply, Equiv.refl_symm, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ] using
      uvSection_sum_pinnedReceivingProducts (Equiv.refl (Fin (n + 2))) w
  rw [add_mul, mul_assoc, mul_assoc, show defect * columns = ∑ a, f rootDefect a from (hSum _).symm,
    show pinned * columns = ∑ a, f rootMass a from (hSum _).symm,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  let j : FiniteVolumeJetIndex Γ[d.T] := ⟨n, a⟩
  have hFactor := uvSectionS8ShortHistoryChangesAt_eq_pinnedProduct_of_gauged_free_eq d j h σ e C₀
    (R j) hu hv (fun label q => (hNative label _ _).trans (hColumn j label q).symm)
  simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply, Fin.cons_zero,
    hRoot, hColumn, div_one] at hFactor
  change uvSectionS8ShortHistoryChangesAt d j h σ C₀ (R j) =
    (B C * (atRoot (p 0) (a.1 0) - root (p 0) (a.1 0)) +
      (B C - B C₀) * root (p 0) (a.1 0)) *
      ∏ q : Fin (n + 1), free (p q.succ) (a.1 q.succ) (a.2 q) at hFactor
  rw [hFactor, norm_mul, norm_prod]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_add_le _ _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    (pow_nonneg (half_pos s.property).le _)).trans_eq ?_
  simp only [jetWordOrder, Fin.sum_univ_succ, pow_add, Finset.prod_pow_eq_pow_sum,
    norm_mul, f, rootDefect, rootMass, col, weight, Finset.prod_mul_distrib]
  ring

/-- Normalize the principal receivers in the section mass units. The reciprocal
native colour gauge gives exact free-slot agreement in those same units. -/
theorem uvSectionS8ShortReceivers_exists_gauged_of_rate
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0)
    {M a a' κ Ci Cg κ' sc' Ci' Cg' : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (HN : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ' sc' Ci' Cg')
    (ha : 0 < a) (ha' : 0 ≤ a') (hExt : a' ≤ P.C.externalExponent)
    (hrate : 2 * a' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < a') :
    let O := P.O d.i d.y
    let D := physicalNativeShellChart (movingNativeChart O)
    let u : ℂ := Real.sqrt P.C.scale
    ∃ (u' : ℂ) (root : (Fin (Fintype.card X[d.T]) × Fin 2) → JetLeg → ℂ)
      (free : (Fin (Fintype.card X[d.T]) × Fin 2) → JetLeg → Q[d.T] → ℂ),
      let v := u / u'
      u' ≠ 0 ∧
      (-(lastModeFourierNormalization d.T * (↑(Fintype.card X[d.T]) : ℂ)⁻¹) =
        u' * (torusFirstStepModeGauge d.G.twist * u⁻¹)) ∧
      (-(↑(Fintype.card Q[d.T]) * ((lastModeFourierNormalization d.T)⁻¹ *
        torusFirstStepModeGauge d.G.twist)) = u'⁻¹ * u) ∧
      (∀ (j : FiniteVolumeJetIndex Γ[d.T]) p q,
        Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p q) 𝓕
          (𝓝 (Fin.cases (root p (j.2.1 0)) (fun l => free p (j.2.1 l.succ) (j.2.2 l)) q))) ∧
      (∀ p α x, (if p.2 = 0 then v else v⁻¹) *
        (uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
          p (α, x) / finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist D) α.1 x) =
          (if p.2 = 0 then u else u⁻¹) * free p α x) ∧
      (∀ p, (∑ w : JetLeg × Q[d.T], (s.val / 2) ^ w.1.2.order *
        ‖(if p.2 = 0 then u else u⁻¹) * free p w.1 w.2‖) ≤
        2 * Fintype.card JetLeg * P.C.externalMass) ∧
      (∀ p, (∑ α : JetLeg, ‖(if p.2 = 0 then u else u⁻¹) * root p α‖ *
        (s.val / 2) ^ α.2.order *
          Real.exp (a * Real.sqrt ((s.val / 2) *
            uvFieldPrincipalOutgoingLength (uvSectionOwners d.T 0) p 0))) ≤
        2 * Fintype.card JetLeg * P.C.externalMass) := by
  classical
  intro O D u
  obtain ⟨u', hu', huW, huB⟩ :=
    uvSection_shortNativeLift_reciprocalColourGauge d.T d.G.twist P.C.scale_pos
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 P.C.scale_pos).ne'
  obtain ⟨root, free, hR⟩ := uvSectionS8ShortImageReceiver_exists_slotLimits_of_rate
    d hM H ha ha' hExt hrate hsmall hscale hgap
  let j₀ (α : JetLeg) (x : Q[d.T]) : FiniteVolumeJetIndex Γ[d.T] :=
    ⟨0, fun _ => α, fun _ => x⟩
  refine ⟨u', root, free, hu', huW, huB, hR, ?_, ?_, ?_⟩
  · intro p α x
    have hL := hR (j₀ α x) p (0 : Fin 1).succ
    simp only [Fin.cases_succ, j₀] at hL
    have he := uvSectionS8ShortFreeReceiver_eq_native d hr hM H HN ha ha' hExt
      hrate hsmall hscale hgap (j₀ α x) (0 : Fin 1) p u' (free p α x) huW huB hL
    change (if p.2 = 0 then u' else u'⁻¹) * free p α x =
      uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
        p (α, x) / finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist D) α.1 x at he
    rw [← he]
    split_ifs
    · field_simp
    · field_simp
  · intro p
    rw [Fintype.sum_prod_type]
    exact uvSectionS8ShortFreeReceiver_mass_of_rate d H ha.le ha' hExt hrate hsmall hscale hgap p
      j₀ (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => rfl) (free p)
      (fun α x => hR (j₀ α x) p (0 : Fin 1).succ)
  · intro p
    exact uvSectionS8ShortRootReceiver_mass_of_rate d H ha.le ha' hExt hrate hsmall hscale hgap p
      (fun α => j₀ α 0) (fun _ => rfl) (root p) (fun α => hR (j₀ α 0) p 0)

private theorem shortCovariance_hasSum_of_commonShapeCap
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {P : VacuumPacketOneMember W support s b}
    {β : ℝ} (d : UVSectionS8PhysicalDatum D P β) (hSupport : 0 < support)
    {shape : {x : ℝ // 0 < x}} (hShape : D.shapeConstant ≤ shape.val)
    (hImageCap : s.val ≤ (uvSectionS8NativeImageCap ⟨support, hSupport⟩ shape).val)
    (hr : d.receivingRadius ≠ 0)
    (a k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis))) :
    let lift (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis))) :=
      uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)
    HasSum (physicalVacuumNativeSiteImage d.frame (P.O d.i d.y) 0 (lift a) (lift k))
      ((physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y) (P.cut d.i)
        d.receivingRadius d.G.sites 0) a k) := by
  classical
  have hCapExists := physicalT3_nativeUVEntry_images_on_member support shape.val
    hSupport shape.property
  have hImageCap' : s.val ≤ Classical.choose hCapExists := by
    change s.val ≤ Classical.choose hCapExists at hImageCap
    exact hImageCap
  obtain ⟨M, c, hM, hc, hEntry⟩ := (Classical.choose_spec hCapExists).2 W s b P hImageCap'
  let lift (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis))) :=
    uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)
  have hx (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis))) :
      (lift i : HexCoord ⧸ rgPeriodLattice d.T.basis) = rgBerezinCoordinateIndex d.T i :=
    physicalT3_uvMatchedSiteLift_project d.T 0 _
  let familyParamEq := congrArg (fun z : DressedDispersionSourceFastFamily =>
    DressedSourceParameter z.toSmall.s₀.val z.toSmall.bStar) d.hFrameFamily
  let scaleParamEq := congrArg₂ DressedSourceParameter d.hScale d.hStar
  let z : DressedSourceParameter (P.fast d.i).toSmall.s₀.val
      (P.fast d.i).toSmall.bStar := d.hFrameFamily ▸ d.frame.member
  have hmember : d.hFrameFamily ▸ d.frame.member = z := rfl
  have hscaleParamEq : scaleParamEq = rfl := Subsingleton.elim _ _
  have hzy : z = d.y := by
    have hm := d.hFrameMember
    rw [eq_mp_trans_shortCarrier familyParamEq scaleParamEq] at hm
    rw [hscaleParamEq] at hm
    have hzEq := fastMember_cast_eq_mp_shortCarrier d.hFrameFamily d.frame.member
    exact hzEq.trans hm
  have h := hEntry D hShape d.hT d.i z d.G d.frame d.hFrameFamily
    hmember d.receivingRadius hr a k (lift a) (lift k) (hx a) (hx k)
  rw [hzy] at h
  exact h.2.1

/-- Both the selected and residual covariance entries in a short history use
the signed image series and have quarter-systole owner separation. -/
theorem uvSectionS8ShortRolePair_covariance_hasSum_and_close
    (d : UVSectionS8PhysicalDatum F P β) (hSupport : 0 < support)
    (floorRate : {x : ℝ // 0 < x})
    {shape : {x : ℝ // 0 < x}} (hShapeCap : F.shapeConstant ≤ shape.val)
    (hcap : s.val ≤ (uvSectionS8JointMemberShortCap
      ⟨support, hSupport⟩ shape floorRate).val)
    (hr : d.receivingRadius ≠ 0)
    {k n : ℕ} (h : UVNativeFieldHistory d.T k) (σ : Equiv.Perm (Fin (n + 2)))
    (e : n + 2 = physicalT3OuterEmittedDegree h.val)
    (hshort : (uvSectionFieldLength F d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true) :
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.val.1)
    let role := firstTreeChoiceRole (fun i => (label i).2 != 0) h.val.2.1.val
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.2.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.2.1.property
    let owner := uvSectionOwners d.T 0 ∘ rgBerezinCoordinateIndex d.T
    let O := P.O d.i d.y
    let C := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i)
      d.receivingRadius d.G.sites 0
    ∀ i j, HasSum (physicalVacuumNativeSiteImage d.frame O 0 (owner (b i)) (owner (w j)))
      (C (b i) (w j)) ∧
      let a := torusFirstStepModeCoordinates (owner (b i)) -
        torusFirstStepModeCoordinates (owner (w j))
      momentumNorm (a.1, a.2) ≤ vacuumTreeSystole d.T / 4 := by
  intro label role b w owner O C i j
  refine ⟨shortCovariance_hasSum_of_commonShapeCap d hSupport hShapeCap
    (uvSectionS8_nativeImageCap_of_jointShortCap hcap) hr
    (b i) (w j), ?_⟩
  obtain ⟨L, hL, hlt⟩ : ∃ L, uvSectionFieldLength F d.hT 0 σ h = some L ∧
      L < vacuumTreeSystole d.T / 4 := by
    cases hlen : uvSectionFieldLength F d.hT 0 σ h with
    | none => simp [hlen] at hshort
    | some L => exact ⟨L, rfl, by simpa [hlen] using hshort⟩
  exact (uvSectionFieldLength_slotSite_owners_modeDist_lt_of_quarter F d.hT 0 σ h e
    (by omega) hL hlt (firstTreeRoleBlackSlot role h.val.2.1.property i)
      (firstTreeRoleWhiteSlot role h.val.2.1.property j)).le

/-- The short mask supplies a planar lift of each endpoint on the same
owner section as the two covariance matrices. -/
theorem uvSectionS8ShortHistory_exists_projectedLifts
    (d : UVSectionS8PhysicalDatum F P β)
    {k : ℕ} (h : UVNativeFieldHistory d.T k)
    (j : FiniteVolumeJetIndex Γ[d.T]) (σ : Equiv.Perm (Fin (j.1 + 2)))
    (e : j.1 + 2 = physicalT3OuterEmittedDegree h.val)
    (hshort : (uvSectionFieldLength F d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true) :
    ∃ (lift : Fin (k + 1) → TorusFirstTreesPlanarInput)
      (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice d.T.basis)) ((lift i).support : Set HexVertex)),
      (∀ i, (h.val.1 i).map id Subtype.val = (lift i).project d.T (hi i)) ∧
      (∀ i, UVSectionKeep F d.T 0 (lift i)) ∧
      (∀ i x, x ∈ (lift i).support → uvSectionOwners d.T 0 (x.1 : X[d.T]) = x.1) := by
  classical
  have hLift (i : Fin (k + 1)) := uvSectionS8_shortHistory_endpoint_mem_of_ballPatch
    d (uvSectionBall d.T 0) (Finset.Subset.rfl) j σ k h e.symm hshort i
  have hWitness (i : Fin (k + 1)) :
      ∃ p, UVSectionKeep F d.T 0 p ∧
        ∃ hi : Set.InjOn (quotientHex (rgPeriodLattice d.T.basis)) (p.support : Set HexVertex),
          (h.val.1 i).map id Subtype.val = p.project d.T hi := by
    have hmem := hLift i
    unfold uvSectionEndpoints at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨p, _, hKeep, hi, hp⟩ := hmem
    exact ⟨p, hKeep, hi, hp⟩
  choose lift hKeep hi hp using hWitness
  exact ⟨lift, hi, hp, hKeep, fun i x hx =>
    physicalT3_uvMatchedSiteLift_eq_of_short d.T 0 x.1 ((hKeep i).support_inBall x hx)⟩

/-- Apply the all-degree selected-line and residual-column prices to the
physical short permutation's own covariance difference and owner lifts. -/
theorem uvSectionS8ShortAllocatedDifference_enorm_le_of_projectedCap
    (d : UVSectionS8PhysicalDatum F P β) (hSupport : 0 < support)
    (floorRate : {x : ℝ // 0 < x})
    {shape : {x : ℝ // 0 < x}} (hShapeCap : F.shapeConstant ≤ shape.val) (hcap : s.val ≤ (uvSectionS8JointMemberShortCap
      ⟨support, hSupport⟩ shape floorRate).val)
    (hr : d.receivingRadius ≠ 0) {k n : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (n + 2))) (e : n + 2 = z.2.val.degree)
    (hshort : (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true)
    (hy₀ : d.G.twist 0 = 1) (hy₁ : ‖d.G.twist 1‖ = 1) (hy₂ : ‖d.G.twist 2‖ = 1)
    {η a M A₀ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀)
    (hA₀η : Real.sqrt A₀ ≤ η / 4) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U V : HexCoord → K) (hU : ∀ x, ‖U x‖ ≤ η / 4) (hV : ∀ x, ‖V x‖ ≤ η / 4)
    (lift : Fin (k + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice d.T.basis)) ((lift i).support : Set HexVertex))
    (hp : ∀ i, ((uvSmallTupleToField z).val.1 i).map id Subtype.val = (lift i).project d.T (hi i))
    (hlift : ∀ i x, x ∈ (lift i).support → uvSectionOwners d.T 0 (x.1 : X[d.T]) = x.1)
    (A : UVNativeFieldEndpoint d.T → ℝ≥0∞) :
    let O := P.O d.i d.y
    let w := d.i.val
    let h := uvSmallTupleToField z
    let C := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i) d.receivingRadius d.G.sites 0
    let C₀ i j := physicalVacuumNativeSiteImage d.frame O 0
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T j)) 0
    let B C' := physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist C'
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    let row x := ‖physicalVacuumNativeLatticeRow d.frame.family d.frame.member O 0 x‖
    let mass x := firstIntegrationSpatialWeight a x * row x
    let line i j := (vacuumShortQuotientLine d.T mass
      (rgBerezinCoordinateIndex d.T i) (rgBerezinCoordinateIndex d.T j) : ℂ)
    let cost i t := vacuumPlanarInputPatch P.packingSize (P.packing d.i) t (lift i)
    let det i t := ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch d.T P.packingSize
      (P.packing d.i) t (lift i) (hi i)) (torusEntropyPatches_actualBerezinPatchKernel d.T w d.G.twist)).det‖
    let coeff i t := vacuumTorusEndpointSplitMass d.Q d.hT w d.G.twist t (h.val.1 i)
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup d.frame.family d.frame.member) O 0
    let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
    (∀ x y, (∑ l : Fin 3, rgBerezinLiquidEdgeWeight w l * d.G.twist l *
      physicalVacuumNativeSiteImage d.frame O 0 (x + honeycombOffset l) y 0) =
      (if x = y then 1 else 0) + ⟪U x, V y⟫_ℂ) →
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ M →
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖(fun q => kasteleynSymbol w q * symbol q - 1)
      (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ A₀ →
    Summable row → (∑' x, row x) ≤ M → Summable mass →
    (∀ i, (∀ t, coeff i t ≠ 0 → det i t ≠ 0) ∧
      (∑ t, ENNReal.ofReal (coeff i t / det i t * (Real.exp (5 * η * (cost i t).1) *
        (1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)) ^
          Fintype.card (cost i t).2.2.Residual))) ≤ A (h.val.1 i)) →
    ‖B C - B C₀‖ₑ ≤ ENNReal.ofReal (Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole d.T / 4)) *
      (η⁻¹ + 2 / η ^ 2 * (∑' x, mass x) * (4 * Real.exp 4))) *
      ((z.2.val.selectedMass 0 line * (ENNReal.ofReal ((4 * Real.exp 4) ^ (k + z.2.val.degree / 2)) *
        ∏ i, uvShortProjectedActivity η A (h.val.1 i))) / ((k + 1).factorial : ℝ≥0∞)) := by
  classical
  intro O w h C C₀ B row mass line cost det coeff symbol χs hPlane hSpec hRest hSum hMass hWeighted hA
  have hChart : d.frame.family.source.chart = kasteleynFamilyChart w := by
    rw [d.hFrameFamily]
    rfl
  have hScale : firstStepFamilyMovingSupportConstant d.frame.family.source * d.frame.family.s₀.val ≤ P.d := by
    rw [d.hFrameFamily]
    change firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w (P.Wt d.i)) *
      s.val ≤ P.d
    rw [P.support_eq, P.d_eq]
  have hO := uvSectionLongNativeFrameChart_of_binding P d.i d.G O d.y d.frame
    d.hFrameFamily d.hScale d.hStar d.hFrameMember
  have hPairs := uvSectionS8ShortRolePair_covariance_hasSum_and_close d hSupport floorRate hShapeCap hcap hr
    h σ (e.trans (uvSmallTupleToField_degree z).symm) hshort
  have hCompare := physicalT3_uvTuple_shortBBFDifference_le_of_projectedCap_allDegrees d.Q d.hT d.G
    d.frame O w P.d P.d_pos (P.angle d.i) hChart hScale hO (P.inside d.i) (P.cut d.i)
    (P.cut_eq d.i) (P.sep d.i) d.receivingRadius hr z.2.val z.2.property (fun _ => rfl)
    lift hi hp (uvSectionOwners d.T 0) (physicalT3_uvMatchedSiteLift_project d.T 0) hlift
    P.packingSize (P.packing d.i) hy₀ hy₁ hy₂ hη ha hM hA₀ hA₀η U V hU hV
    hPlane hSpec hRest hSum hMass A 1
    (by simpa only [ite_self, one_mul, coeff, det, cost, h, uvSmallTupleToField,
      UVNativeTupleHistory.assign] using hA) hWeighted
    (fun _ => (hPairs _ _).1) (fun _ => (hPairs _ _).2)
    (fun _ _ => (hPairs _ _).1) (fun _ _ => (hPairs _ _).2)
  exact hCompare.2.2

/-- Spend the chart diameter against the common image decay and return the
ordered factorial to the price of the actual inverse pin. -/
theorem uvSectionS8ShortPermutationLimitMass_enorm_le_pinnedPrice_of_zeroChart
    (d : UVSectionS8PhysicalDatum F P β) {κ ρ a H θ K B : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hH : F.shapeConstant ≤ H)
    (hshape : rgTorusShapeNorm d.T ≤ H) (ha : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2)
    (hθ : 0 ≤ θ)
    (mass : HexCoord → ℝ) (activity : UVNativeFieldEndpoint d.T → ℝ≥0∞)
    (leg : QuotientHexVertex (rgPeriodLattice d.T.basis) → ℝ≥0∞)
    (C₀ : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ)
    (R : (j : FiniteVolumeJetIndex Γ[d.T]) →
      (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
    {k : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (z.2.val.degree - 2 + 2))) :
    let n := z.2.val.degree - 2
    let sc := s.val / 2
    let root := Real.sqrt (sc * (vacuumTreeSystole d.T / 4))
    let pin := uvSlotOfDegree n (σ.symm 0) z
    let line i j := (vacuumShortQuotientLine d.T mass
      (rgBerezinCoordinateIndex d.T i) (rgBerezinCoordinateIndex d.T j) : ℂ)
    let common := (z.2.val.selectedMass 0 line * (ENNReal.ofReal (K ^ (k + z.2.val.degree / 2)) *
      ∏ i, activity (.inl (z.1 i).val))) / ((k + 1).factorial : ℝ≥0∞)
    ENNReal.ofReal (sc ^ 2 * ((n + 2).factorial : ℝ) *
        uvSectionS8ShortPermutationLimitMass d 0 ρ C₀ R z σ) ≤
      ENNReal.ofReal (θ ^ (n + 2) * B * Real.exp (-(a * root))) *
        (common * leg (z.2.val.emitter pin).2) →
    ENNReal.ofReal (uvSectionS8ShortPermutationLimitMass d κ ρ C₀ R z σ) ≤
      uvSectionS8ShortPinnedPrice mass activity leg θ K
        (ENNReal.ofReal (B / sc ^ 2 * Real.exp (-((a / 2) * root)))) z pin /
        ((n + 2).factorial : ℝ≥0∞) := by
  intro n sc root pin line common hZero
  let v := uvSectionS8ShortPermutationLimitMass d 0 ρ C₀ R z σ
  have hEven : Even z.2.val.degree := uvSmallTupleToField_degree z ▸
    physicalT3OuterEmittedDegree_even (uvSmallTupleToField z).val
  have he : n + 2 = z.2.val.degree := by
    obtain ⟨m, hm⟩ := hEven
    have hp := z.2.property
    dsimp only [n]
    omega
  have hsc : 0 < sc := half_pos s.property
  have hfac : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have hscale : 0 < sc ^ 2 * ((n + 2).factorial : ℝ) := mul_pos (pow_pos hsc _) hfac
  have hChart := uvSectionS8ShortPermutationLimitMass_absorb_chart d hκ hρ hH hshape ha C₀ R z σ
  have hAbsorb : uvSectionS8ShortPermutationLimitMass d κ ρ C₀ R z σ ≤
      Real.exp ((a / 2) * root) * v := by
    have h := mul_le_mul_of_nonneg_left hChart (Real.exp_nonneg (a * root))
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul,
      show a * root + -((a / 2) * root) = (a / 2) * root by ring] at h
    exact h
  have hRatio : 0 ≤ Real.exp ((a / 2) * root) / (sc ^ 2 * ((n + 2).factorial : ℝ)) :=
    div_nonneg (Real.exp_nonneg _) hscale.le
  refine (ENNReal.ofReal_le_ofReal hAbsorb).trans ?_
  rw [show Real.exp ((a / 2) * root) * v =
      (Real.exp ((a / 2) * root) / (sc ^ 2 * ((n + 2).factorial : ℝ))) *
        (sc ^ 2 * ((n + 2).factorial : ℝ) * v) by field_simp]
  rw [ENNReal.ofReal_mul hRatio]
  refine (mul_le_mul' le_rfl hZero).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hRatio]
  have hr : Real.exp ((a / 2) * root) / (sc ^ 2 * ((n + 2).factorial : ℝ)) *
      (θ ^ (n + 2) * B * Real.exp (-(a * root))) =
      (θ ^ z.2.val.degree * (B / sc ^ 2 * Real.exp (-((a / 2) * root)))) /
        ((n + 2).factorial : ℝ) := by
    have hExp : Real.exp ((a / 2) * root) * Real.exp (-(a * root)) =
        Real.exp (-((a / 2) * root)) := by
      rw [← Real.exp_add, show (a / 2) * root + -(a * root) = -((a / 2) * root) by ring]
    calc
      _ = θ ^ (n + 2) * B * (Real.exp ((a / 2) * root) * Real.exp (-(a * root))) /
          (sc ^ 2 * ((n + 2).factorial : ℝ)) := by ring
      _ = _ := by rw [hExp, he]; ring
  rw [hr, ENNReal.ofReal_div_of_pos hfac,
    ENNReal.ofReal_mul (pow_nonneg hθ _), ENNReal.ofReal_natCast]
  change _ = (ENNReal.ofReal (θ ^ z.2.val.degree) *
    ENNReal.ofReal (B / sc ^ 2 * Real.exp (-((a / 2) * root))) * common *
      leg (z.2.val.emitter pin).2) / ((n + 2).factorial : ℝ≥0∞)
  simp only [div_eq_mul_inv]
  ac_rfl

/-- The normalized zero-chart comparison gives the product-filter fibre
price for the same physical history, with a pin chosen among its emitters. -/
theorem uvSectionS8ShortFibrePrice_of_zeroChart
    (d : UVSectionS8PhysicalDatum F P β) {κ ρ a H θ K B M : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hH : F.shapeConstant ≤ H)
    (hshape : rgTorusShapeNorm d.T ≤ H) (ha : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2)
    (hθ : 0 ≤ θ) (hM₀ : 0 ≤ M)
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (mass : HexCoord → ℝ) (activity : UVNativeFieldEndpoint d.T → ℝ≥0∞)
    (leg : QuotientHexVertex (rgPeriodLattice d.T.basis) → ℝ≥0∞)
    (R : (j : FiniteVolumeJetIndex Γ[d.T]) →
      (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
    (hR : ∀ j p q, Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p q) 𝓕
      (𝓝 (R j p q))) :
    let sc := s.val / 2
    let root := Real.sqrt (sc * (vacuumTreeSystole d.T / 4))
    let C₀ i j := physicalVacuumNativeSiteImage d.frame (P.O d.i d.y) 0
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T j)) 0
    let line i j := (vacuumShortQuotientLine d.T mass
      (rgBerezinCoordinateIndex d.T i) (rgBerezinCoordinateIndex d.T j) : ℂ)
    (∀ k (z : UVSmallTupleCarrier F d.T k) (σ : Equiv.Perm (Fin (z.2.val.degree - 2 + 2))),
      let n := z.2.val.degree - 2
      let pin := uvSlotOfDegree n (σ.symm 0) z
      let common := (z.2.val.selectedMass 0 line * (ENNReal.ofReal (K ^ (k + z.2.val.degree / 2)) *
        ∏ i, activity (.inl (z.1 i).val))) / ((k + 1).factorial : ℝ≥0∞)
      ENNReal.ofReal (sc ^ 2 * ((n + 2).factorial : ℝ) *
          uvSectionS8ShortPermutationLimitMass d 0 ρ C₀ R z σ) ≤
        ENNReal.ofReal (θ ^ (n + 2) * B * Real.exp (-(a * root))) *
          (common * leg (z.2.val.emitter pin).2)) →
    ∃ pin : ∀ k (z : UVSmallTupleCarrier F d.T k), Fin z.2.val.degree,
      UVSectionS8ShortFibrePrice d κ ρ (fun k z => uvSectionS8ShortPinnedPrice mass activity leg θ K
        (ENNReal.ofReal (B / sc ^ 2 * Real.exp (-((a / 2) * root)))) z (pin k z)) := by
  intro sc root C₀ line hZero
  exact uvSectionS8ShortFibrePrice_of_pinnedPermutationLimits d hρ mass activity leg θ K _
    (fun _ z σ => uvSectionS8ShortPermutationLimitMass d κ ρ C₀ R z σ)
    (fun _ z σ => uvSectionS8ShortPermutationMass_tendsto_zeroImage d κ ρ hM₀ hM R hR z σ)
    (fun k z σ => uvSectionS8ShortPermutationLimitMass_enorm_le_pinnedPrice_of_zeroChart d
      hκ hρ hH hshape ha hθ mass activity leg C₀ R z σ (hZero k z σ))

end TiltedIsing.Impl.RG.Packet3

