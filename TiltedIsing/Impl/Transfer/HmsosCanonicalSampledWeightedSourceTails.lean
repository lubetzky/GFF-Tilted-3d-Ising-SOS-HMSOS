-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceDomination
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedOutputFibre
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTorusLift
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletPlanarMixed
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularSummation
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFiniteMass
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
import TiltedIsing.Impl.RG.CoefficientRgUniformSliceInteraction
import TiltedIsing.Impl.RG.FirstSourcesMixedMultipliers
import TiltedIsing.Impl.RG.FirstStepFamilySourceFreeSpatial
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusReserve
import TiltedIsing.Impl.RG.TorusFirstTreesPlanarSplit
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalTail
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPlanarMass
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedSummation
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTailDiameter
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTorusTail
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceMarks
import Mathlib.Tactic

/-! # The three source-dependent ultraviolet tails in the physical output norm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal

/-- The output norm uses the same reflected quotient diameter as the regular
physical history, with a fixed degree weight. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] noncomputable def hmsosSampledUVSourceOutputWeight
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (q cD : ℝ) (U : Finset (Fin (2 * d))) : ℝ :=
  q ^ U.card * Real.exp (cD * Real.sqrt
    (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
      (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))

/-- A degree weight at most one preserves the regular history bound in
the same reflected diameter. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceOutputWeight_le_of_degree_le_one
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (cD : ℝ) (U : Finset (Fin (2 * d))) :
    hmsosSampledUVSourceOutputWeight out q cD U ≤
      Real.exp (cD * Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
        (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U)) :=
  mul_le_of_le_one_left (Real.exp_nonneg _) (pow_le_one₀ hq hq₁)

/-- Project absolute planar output positions to the physical exterior chart.
The row below retains the original degree on every contributing fibre. -/
@[expose] noncomputable def hmsosSampledUVSourceOutputProjection
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (S : Finset FieldOccurrence) : Finset (Fin (2 * d)) :=
  S.image (out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex)

/-- The signed planar row at a fixed labelled input, before summing the
input series. The phase is evaluated on the individual absolute output
lift. The degree test implements the zero exterior image of a collision. -/
@[expose] noncomputable def hmsosSampledUVSourceProjectedRow
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (row phase : Finset FieldOccurrence → ℂ) (U : Finset (Fin (2 * d))) : ℂ :=
  ∑' S : hmsosSampledUVSourceOutputProjection out ⁻¹' {U},
    if S.val.card = (hmsosSampledUVSourceOutputProjection out S.val).card then
      phase S.val * row S.val
    else 0

/-- Spend a common part of the stretched-exponential rate on the output
diameter and absorb the source-count prefactor into the torus-size cutoff.
The decay and degree weights precede the support, torus and twist.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceTail_weightedMass_le_of_degreeMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (outputs : Finset (Finset (Fin (2 * d)))) {I : Type*}
    (row : I → Finset (Fin (2 * d)) → ℂ)
    {q cD b B : ℝ} (hq : 0 ≤ q) (hcD : 0 ≤ cD) (hb : 0 < b) (hB : 0 ≤ B)
    (hreserve : cD * Real.sqrt (2 * F.shapeConstant) ≤ 2 * b)
    (hsize : (B / b) ^ 2 ≤ (T.scale : ℝ))
    (hmass : (∑ U ∈ outputs, ENNReal.ofReal (q ^ U.card) * ∑' i, ENNReal.ofReal ‖row i U‖) ≤
      ENNReal.ofReal (Real.exp (-(4 * b) * Real.sqrt (T.scale : ℝ))) * ENNReal.ofReal B) :
    (∑ U ∈ outputs, ENNReal.ofReal (hmsosSampledUVSourceOutputWeight out q cD U) *
      ∑' i, ENNReal.ofReal ‖row i U‖) ≤
      ENNReal.ofReal (Real.exp (-b * Real.sqrt (T.scale : ℝ))) := by
  let mass U := ENNReal.ofReal (q ^ U.card) * ∑' i, ENNReal.ofReal ‖row i U‖
  have hhalf : (4 * b) / 2 = 2 * b := by ring
  have hw := hmsosSampledUVTail_diameterWeighted_le F hT
    (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) outputs mass false
    hcD (by positivity : 0 ≤ 4 * b) (hhalf.symm ▸ hreserve) (ENNReal.ofReal B) hmass
  calc
    _ = ∑ U ∈ outputs, ENNReal.ofReal (Real.exp (cD * Real.sqrt
        (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
          (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))) * mass U := by
      apply Finset.sum_congr rfl
      intro U _
      rw [hmsosSampledUVSourceOutputWeight, ENNReal.ofReal_mul (pow_nonneg hq _)]
      dsimp only [mass]
      ac_rfl
    _ ≤ ENNReal.ofReal (Real.exp (-(2 * b) * Real.sqrt (T.scale : ℝ))) * ENNReal.ofReal B := by
      simpa only [hhalf] using hw
    _ ≤ _ := by
      rw [mul_comm, ← ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal (hmsosSampledUVRate_absorb_of_size hb hB (by positivity) hsize)

/-- The physical exceptional torus tail in the reflected diameter norm.
The input mass is the raw site estimate, before the physical exterior map.
The connected factorial and centered multiplier remain in the signed
coefficient. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVExceptionalTorus_weightedMass_le_of_rawMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (m : ι)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    (hext : ∀ k, K.externalMultiplier m k =
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (outputs : Finset (Finset (Fin (2 * d)))) (rB rW : ℝ)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (cutoff : ℝ)
    {q q₀ cD b B : ℝ} (hq : 0 ≤ q) (hcD : 0 ≤ cD) (hb : 0 < b) (hB : 0 ≤ B)
    (hdegree : q * (max |rB| |rW| * C.externalMass) ≤ q₀)
    (hreserve : cD * Real.sqrt (2 * F.shapeConstant) ≤ 2 * b)
    (hsize : (B / b) ^ 2 ≤ (T.scale : ℝ)) :
    let Δ (i : HmsosSampledUVTorusTuple T E) :=
      hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
        hmsosSampledUVTupleSource i.2 0
    let exceptional := (hmsosSampledUVRegularTorusSet T E cutoff)ᶜ
    let torus i U := Δ i *
      hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U rB rW i
    (∑' i : HmsosSampledUVTorusTuple T E, if i ∈ exceptional then
      ∑ U, ENNReal.ofReal (q₀ ^ U.card *
        ‖Δ i * hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i U‖)
      else 0) ≤ ENNReal.ofReal (Real.exp (-(4 * b) * Real.sqrt (T.scale : ℝ))) * ENNReal.ofReal B →
    (∑ U ∈ outputs, ENNReal.ofReal (hmsosSampledUVSourceOutputWeight out q cD U) *
      ∑' i : exceptional, ENNReal.ofReal ‖torus i.val U‖) ≤
      ENNReal.ofReal (Real.exp (-b * Real.sqrt (T.scale : ℝ))) := by
  intro Δ exceptional torus hraw
  have hprojected := hmsosSampledUVExceptionalTorus_projectedMass_le_of_rawMass
    F β ξ hT w K m cut fast z y hext out rB rW hq hdegree E A cutoff
  apply hmsosSampledUVSourceTail_weightedMass_le_of_degreeMass F hT out outputs
    (fun i : exceptional => torus i.val) hq hcD hb hB hreserve hsize
  calc
    _ = ∑' i : exceptional, ∑ U ∈ outputs, ENNReal.ofReal (q ^ U.card * ‖torus i.val U‖) := by
      simp only [← ENNReal.tsum_mul_left, ← ENNReal.ofReal_mul (pow_nonneg hq _)]
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ ∑' i : exceptional, ∑ U, ENNReal.ofReal (q ^ U.card * ‖torus i.val U‖) :=
      ENNReal.tsum_le_tsum fun _ => Finset.sum_le_sum_of_subset (Finset.subset_univ outputs)
    _ ≤ _ := by
      have hsub : (∑' i : exceptional, ∑ U, ENNReal.ofReal (q ^ U.card * ‖torus i.val U‖)) =
          ∑' i, if i ∈ exceptional then ∑ U, ENNReal.ofReal (q ^ U.card * ‖torus i U‖) else 0 := by
        simpa only [Set.indicator] using
          tsum_subtype exceptional (fun i => ∑ U, ENNReal.ofReal (q ^ U.card * ‖torus i U‖))
      rw [hsub]
      exact hprojected.trans hraw

/-- Read a planar tail on the physical quotient chart in the same norm as
the torus estimate. This applies to either omitted or colliding labelled
inputs, with absolute summability of the signed row at every output.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPlanarTail_weightedMass_le_of_absoluteMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (outputs : Finset (Finset (Fin (2 * d)))) {I : Type*}
    (row phase : I → Finset FieldOccurrence → ℂ) (hphase : ∀ i S, ‖phase i S‖ ≤ 1)
    {q cD b B : ℝ} (hq : 0 < q) (hcD : 0 ≤ cD) (hb : 0 < b) (hB : 0 ≤ B)
    (hreserve : cD * Real.sqrt (2 * F.shapeConstant) ≤ 2 * b)
    (hsize : (B / b) ^ 2 ≤ (T.scale : ℝ))
    (hmass : (∑' i, ∑' S, ENNReal.ofReal (q ^ S.card * ‖row i S‖)) ≤
      ENNReal.ofReal (Real.exp (-(4 * b) * Real.sqrt (T.scale : ℝ))) * ENNReal.ofReal B) :
    let plane i := hmsosSampledUVSourceProjectedRow out (row i) (phase i)
    (∀ U ∈ outputs, Summable (fun i => ‖plane i U‖)) ∧
    (∑ U ∈ outputs, ENNReal.ofReal (hmsosSampledUVSourceOutputWeight out q cD U) *
      ∑' i, ENNReal.ofReal ‖plane i U‖) ≤ ENNReal.ofReal (Real.exp (-b * Real.sqrt (T.scale : ℝ))) := by
  intro plane
  obtain ⟨_, hs, hw⟩ := hmsosSampledUVSeedPlanarRows_le_of_absoluteMass
    (hmsosSampledUVSourceOutputProjection out) Finset.card row phase hphase outputs hq
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hmass
  exact ⟨hs, hmsosSampledUVSourceTail_weightedMass_le_of_degreeMass F hT out outputs plane
    hq.le hcD hb hB hreserve hsize hw⟩

/-- Omitted embedded planar tuples and colliding planar tuples have the
same positive decay in the physical output norm. The old padded Gram and
rooted budgets are used at the same degree weight as the torus tail.
The only source-count cost is the size cutoff. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPlanarTails_weightedMass_le_of_reservedMass
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (cutoff : ℝ) {a q cD b δ : ℝ} (ha : 0 ≤ a) (hq : 0 < q)
    (hcD : 0 ≤ cD) (hb : 0 < b) (hδ : 0 ≤ δ)
    (homit : 4 * b ≤ 2 * a * cutoff)
    (hcollide : 4 * b ≤ a / Real.sqrt (6 * F.shapeConstant))
    (hreserve : cD * Real.sqrt (2 * F.shapeConstant) ≤ 2 * b)
    (hsize : (δ * (hmsosSampledUVSourceSupport E).card / b) ^ 2 ≤ (T.scale : ℝ))
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (base : FirstSourceFiniteInput E → ℝ≥0∞)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (outputs : Finset (Finset (Fin (2 * d))))
    (phase : Finset FieldOccurrence → ℂ) (hphase : ∀ S, ‖phase S‖ ≤ 1) :
    let input := firstSourceFiniteInputMap E
    let coeff := hmsosSampledUVPlanarInputCoefficient Q D.weights E
    let support := hmsosSampledUVPlanarInputSupport (E := E)
    let reserve p := ENNReal.ofReal (Real.exp (a * (support p).card)) * (2 * base p)
    let edge x y := firstStepFamilyEndpointEdges D (2 * a)
      (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
    let row i S := hmsosMovingFirstStepSourceSummand Q D L M sites member E A S i
    let plane i := hmsosSampledUVSourceProjectedRow out (row i) phase
    let omitted := {i : hmsosSampledUVEmbeddedPlanarSet T E //
      i.val ∉ hmsosSampledUVSmallPlanarSet T E cutoff}
    let collision := (hmsosSampledUVEmbeddedPlanarSet T E)ᶜ
    let weight := hmsosSampledUVSourceOutputWeight out q cD
    let rate := ENNReal.ofReal (Real.exp (-b * Real.sqrt (T.scale : ℝ)))
    (∀ X ∈ ({0, A} : Finset (CoefficientRgFiniteSource E)), ∀ p, coeff X p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (input p)).2.2 D.weights).det ≠ 0) →
    (∀ X ∈ ({0, A} : Finset (CoefficientRgFiniteSource E)), ∀ p,
      ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
        (firstSourceCombinedData L M (input p)).2.2 (2 * q) (coeff X p) W B) ≤ base p) →
    (∀ x, firstTreePatternSeries support reserve edge x ≤ ENNReal.ofReal δ) →
    (∀ U ∈ outputs, Summable (fun i => ‖plane i U‖)) ∧
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) * ∑' i : omitted, ENNReal.ofReal ‖plane i.val.val U‖) ≤ rate ∧
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) * ∑' i : collision, ENNReal.ofReal ‖plane i.val U‖) ≤ rate := by
  intro input coeff support reserve edge row plane omitted collision weight rate hdet hbase hroot
  obtain ⟨hall, homitted, hcollision⟩ := hmsosSampledUVPlanarSummand_tails_le_of_reservedMass
    Q hT D L M sites member E A a q cutoff ha hq.le Cg u W B hgram base (ENNReal.ofReal δ)
    hdet hbase hroot
  let prefactor : ℝ := δ * (hmsosSampledUVSourceSupport E).card
  have hP : 0 ≤ prefactor := by dsimp only [prefactor]; positivity
  have hcoerce : ENNReal.ofReal δ * ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞) =
      ENNReal.ofReal prefactor := by
    dsimp only [prefactor]
    rw [ENNReal.ofReal_mul hδ, ENNReal.ofReal_natCast]
  have hfinite : ENNReal.ofReal prefactor ≠ ⊤ := ENNReal.ofReal_ne_top
  have hN : 1 ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hsqrt : Real.sqrt (T.scale : ℝ) ≤ (T.scale : ℝ) :=
    (Real.sqrt_le_left (zero_le_one.trans hN)).mpr (by
      rw [pow_two]
      exact le_mul_of_one_le_left (zero_le_one.trans hN) hN)
  have hdecay₁ : Real.exp (-a * (2 * (cutoff * (T.scale : ℝ)))) ≤
      Real.exp (-(4 * b) * Real.sqrt (T.scale : ℝ)) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = -(2 * a * cutoff) * (T.scale : ℝ) := by ring
      _ ≤ -(4 * b) * (T.scale : ℝ) :=
        mul_le_mul_of_nonneg_right (neg_le_neg homit) (zero_le_one.trans hN)
      _ ≤ _ := mul_le_mul_of_nonpos_left hsqrt (by linarith)
  have hdecay₂ : Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))) ≤
      Real.exp (-(4 * b) * Real.sqrt (T.scale : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [Real.sqrt_div (zero_le_one.trans hN),
      show -a * (Real.sqrt (T.scale : ℝ) / Real.sqrt (6 * F.shapeConstant)) =
        -(a / Real.sqrt (6 * F.shapeConstant)) * Real.sqrt (T.scale : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hcollide) (Real.sqrt_nonneg _)
  rw [hcoerce] at hall homitted hcollision
  obtain ⟨_, hs, _⟩ := hmsosSampledUVSeedPlanarRows_le_of_absoluteMass
    (hmsosSampledUVSourceOutputProjection out) Finset.card row (fun _ => phase)
    (fun _ => hphase) outputs hq hfinite hall
  refine ⟨hs, ?_, ?_⟩
  · exact (hmsosSampledUVPlanarTail_weightedMass_le_of_absoluteMass F hT out outputs
      (fun i : omitted => row i.val.val) (fun _ => phase) (fun _ => hphase)
      hq hcD hb hP hreserve hsize
      (homitted.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hdecay₁) le_rfl))).2
  · exact (hmsosSampledUVPlanarTail_weightedMass_le_of_absoluteMass F hT out outputs
      (fun i : collision => row i.val) (fun _ => phase) (fun _ => hphase)
      hq hcD hb hP hreserve hsize
      (hcollision.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hdecay₂) le_rfl))).2

/-- If the marked physical edges are embedded in the torus, projection
preserves the support-uniform sup-norm upper bound. -/
theorem hmsosSampledUVProjectSources_norm_le_of_injective
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hE : Function.Injective (fun e : E => rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)))
    (e : RGTorusEdgeOrbit T) :
    ‖torusFirstStepProjectSources T E A e‖ ≤ ‖A‖ := by
  unfold torusFirstStepProjectSources
  by_cases h : ∃ j : E, rgPlanarEdgeOrbit T (torusFirstStepSourceEdge j.val) = e
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
      exact norm_le_pi_norm A j
    · intro k _ hk
      exact ite_eq_right (fun he => hk (hE (he.trans hj.symm)))
    · simp
  · simp only [not_exists] at h
    simp [h]

/-- The marked physical source edges embed once the torus exceeds the
finite-source cutoff. The amplitude estimate has constant one.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVProjectSources_norm_le_of_large
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (E : Finset CoefficientRgEdge) :
    ∃ N : ℕ, ∀ (T : RGTorusShape), T ∈ F.tori → N ≤ (T.scale : ℕ) →
      ∀ (A : CoefficientRgFiniteSource E) (e : RGTorusEdgeOrbit T),
        ‖torusFirstStepProjectSources T E A e‖ ≤ ‖A‖ := by
  let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
  obtain ⟨N, hN⟩ := lastModeUVSourceMarks_cutoff F Eₚ
  refine ⟨N, fun T hT hlarge A e => hmsosSampledUVProjectSources_norm_le_of_injective T E A ?_ e⟩
  let lift (j : E) : Eₚ :=
    ⟨torusFirstTreesPlanarSourceEquiv.symm j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩
  intro j k hjk
  have h := (hN T hT hlarge).2 (show rgPlanarEdgeOrbit T (lift j).val.val =
    rgPlanarEdgeOrbit T (lift k).val.val from hjk)
  exact Subtype.ext (torusFirstTreesPlanarSourceEquiv.symm.injective (congrArg Subtype.val h))

/-- A common first-step cutoff interval, fast symbol bound and balance
bound give a positive degree radius and a uniform exceptional torus rate.
The same torus tail is bounded at every smaller degree and admissible
diameter weight. The source radius is fixed before the support and
the torus threshold embeds that support.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVExceptionalTorus_weightedMass_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet) (M cutoff R : ℝ)
    (hM : 0 < M) (hcutoff : 0 < cutoff) (hR : 0 ≤ R) :
    ∃ dmax > 0, ∀ (C : FirstStepFamilyConstants) (dmin : ℝ), 0 < dmin →
      ∃ b ρ qmax : ℝ, 0 < b ∧ 0 < ρ ∧ 0 < qmax ∧
      ∀ᶠ β : ℝ in atTop, let G := F.slice β
      ∀ (hβ : β ∈ G.betaRange) (E : Finset CoefficientRgEdge), ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ G.parameterRange)
        (_cert : RGCoefficientSplitCertificate G β hβ ξ hξ)
        (w : LiquidHoneycombWeights), w ∈ W.weights →
      dmin ≤ C.scale → C.scale ≤ dmax →
      ∀ (T : RGTorusShape) (hT : T ∈ G.tori), N ≤ (T.scale : ℕ) →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → (∀ i, ‖y i‖ = 1) →
      ∀ {ι : Type*} (K : FirstStepFamilyData ι C) (m : ι)
        (fast : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar),
        (∀ x, K.covariance.kernel m x = dressedSourceFastSpatialMatrixElement fast z x) →
        (sourceFastSetup fast z).mu = kasteleynSymbol w →
        (∀ k ∈ physicalMomentumFundamentalSquare,
          ‖movingFastCovarianceSymbol (sourceFastSetup fast z) k‖ ≤ M) →
      ∀ (cut : TorusFirstStepCutoff),
        (∀ k, K.externalMultiplier m k = firstStepFamilyPeriodicExternal
          cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k) →
      ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (rB rW : ℝ),
        |rB| ≤ R → |rW| ≤ R →
      ∀ (q cD : ℝ), 0 ≤ q → q ≤ qmax → 0 ≤ cD →
        cD * Real.sqrt (2 * G.shapeConstant) ≤ 2 * b →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ ρ →
      ∀ outputs : Finset (Finset (Fin (2 * d))),
      let exceptional := (hmsosSampledUVRegularTorusSet T E cutoff)ᶜ
      let torus (i : HmsosSampledUVTorusTuple T E) U :=
        (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
          hmsosSampledUVTupleSource i.2 0) *
            hmsosSampledUVProjectedTorusTupleCoefficient G β ξ hT w cut fast z y out U rB rW i
      (∑ U ∈ outputs, ENNReal.ofReal (hmsosSampledUVSourceOutputWeight out q cD U) *
        ∑' i : exceptional, ENNReal.ofReal ‖torus i.val U‖) ≤
        ENNReal.ofReal (Real.exp (-b * Real.sqrt (T.scale : ℝ))) := by
  obtain ⟨dmax, u, hdmax, hu, charts⟩ :=
    hmsosSampledUVChartRoots_of_externalInputs F hparity hexistence W 1 M zero_le_one
  refine ⟨dmax, hdmax, ?_⟩
  intro C dmin hdmin
  obtain ⟨smax, η, hsmax, hη, _, _, charts⟩ := charts C
  obtain ⟨L, ρ, _, hρ, charts⟩ := charts dmin hdmin
  let b := η * cutoff / 2
  let q₀ := min (Real.sqrt C.scale) (1 / Real.sqrt C.scale) / 3
  let B := 1 + R * C.externalMass
  let qmax := q₀ / B
  have hb : 0 < b := by dsimp only [b]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity [C.externalMass_pos]
  have hq₀ : 0 < q₀ := by dsimp only [q₀]; positivity [C.scale_pos]
  have hqmax : 0 < qmax := div_pos hq₀ hB
  have hq₃ : 3 * q₀ = min (Real.sqrt C.scale) (1 / Real.sqrt C.scale) := by
    dsimp only [q₀]; ring
  have hqw := hq₃.le.trans (min_le_left _ _)
  have hqb := hq₃.le.trans (min_le_right _ _)
  have hrate : 4 * b = 2 * η * cutoff := by dsimp only [b]; ring
  refine ⟨b, ρ, qmax, hb, hρ, hqmax, ?_⟩
  filter_upwards [charts] with β charts
  intro G hβ E
  obtain ⟨N, charts⟩ := charts hβ
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((2 * (E.card : ℝ) / b) ^ 2)
  obtain ⟨N₂, hN₂⟩ := hmsosSampledUVProjectSources_norm_le_of_large G E
  refine ⟨max N (max N₁ N₂), ?_⟩
  intro ξ hξ cert w hw hdlo hdhi T hT hTN y hy hunit ι K m fast z hcov hμ hfast
    cut hext d out rB rW hrB hrW q cD hq hqq hcD hreserve A hA outputs exceptional torus
  have hdegree : q * (max |rB| |rW| * C.externalMass) ≤ q₀ := by
    calc
      _ ≤ q * B := by
        apply mul_le_mul_of_nonneg_left _ hq
        exact (mul_le_mul_of_nonneg_right (max_le hrB hrW) C.externalMass_pos.le).trans
          (le_add_of_nonneg_left zero_le_one)
      _ ≤ qmax * B := mul_le_mul_of_nonneg_right hqq hB.le
      _ = _ := div_mul_cancel₀ _ hB.ne'
  have hsize : (2 * (E.card : ℝ) / b) ^ 2 ≤ (T.scale : ℝ) := hN₁.trans
    (by exact_mod_cast (le_max_left N₁ N₂).trans ((le_max_right N _).trans hTN))
  apply hmsosSampledUVExceptionalTorus_weightedMass_le_of_rawMass G β ξ hT w K m
    cut fast z y hext out outputs rB rW E A cutoff hq hcD hb (by positivity)
    hdegree hreserve hsize
  obtain ⟨chart, hdet, hfree, hbudget⟩ := charts ξ hξ cert w hw 1 0 hdlo hdhi
    zero_le_one le_rfl le_rfl hsmax.le T hT ((le_max_left N _).trans hTN) y hy hunit K m fast z hcov
  let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let Aₜ := torusFirstStepProjectSources T E A
  have hsat (e : RGTorusEdgeOrbit T) : ‖(ρ : ℂ)‖ ≤ ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
  obtain ⟨hsymm, hroot⟩ := hbudget S (fun _ => (ρ : ℂ)) hsat
  simp only [mul_zero] at hsymm hroot
  have hsupp (e : RGTorusEdgeOrbit T) (he : e ∉ S) : Aₜ e = 0 := by
    unfold Aₜ torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun hx => he (Finset.mem_image.mpr ⟨x.val, x.property, hx⟩))
  have hlarge (i : HmsosSampledUVTorusTuple T E) (hi : i ∈ exceptional) :
      2 * (cutoff * (T.scale : ℝ)) ≤ ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ) := by
    apply torusFirstTrees_inputSupport_sum_ge_of_pattern i
    change ¬ (∀ v Q, i.2 v = Sum.inl Q → (rgTorusPatternSize Q : ℝ) < cutoff * (T.scale : ℝ)) at hi
    push Not at hi
    exact hi
  have htuple (i : HmsosSampledUVTorusTuple T E) :=
    hmsosSampledUVWeightedTupleSum_le_of_chartBudgets w fast z hμ M u hM hu hfast
      G β hβ ξ hξ cert T hT y hy hunit chart hdet q₀ hq₀.le hqw hqb (L ^ 2) (sq_nonneg L)
      hfree (fun _ => (ρ : ℂ)) i
  have hAₜ e : ‖Aₜ e‖ ≤ ρ := (hN₂ T hT
    ((le_max_right N₁ N₂).trans ((le_max_right N _).trans hTN)) A e).trans hA
  have htail := hmsosSampledUVWeightedSizeTail_le_of_rootedReserve G β ξ T hT w y
    (sourceFastSetup fast z) S (fun _ => ρ) q₀ hq₀.le _ _ hsymm η hη.le 1 hroot htuple
    (fun i => i ∈ exceptional) (2 * (cutoff * (T.scale : ℝ))) hlarge Aₜ hsupp hAₜ
  have hcard : (rgTorusEdgeFamilySupport S).card ≤ 2 * E.card := by
    calc
      (rgTorusEdgeFamilySupport S).card ≤ S.card * 2 :=
        Finset.card_biUnion_le_card_mul S _ 2 (fun e _ => Finset.card_le_two)
      _ ≤ E.card * 2 := Nat.mul_le_mul_right 2 Finset.card_image_le
      _ = _ := Nat.mul_comm _ _
  have hN : 1 ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hsqrt : Real.sqrt (T.scale : ℝ) ≤ (T.scale : ℝ) :=
    (Real.sqrt_le_left (zero_le_one.trans hN)).mpr (by
      rw [pow_two]
      exact le_mul_of_one_le_left (zero_le_one.trans hN) hN)
  have hm : ((rgTorusEdgeFamilySupport S).card : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (E.card : ℝ)) := by
    rw [show 2 * (E.card : ℝ) = ((2 * E.card : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
    exact_mod_cast hcard
  refine le_trans ?_ (htail.trans ?_)
  · apply le_of_eq
    apply tsum_congr
    intro i
    by_cases hi : i ∈ exceptional
    · exact (ite_eq_left hi).trans (ite_eq_left hi).symm
    · exact (ite_eq_right hi).trans (ite_eq_right hi).symm
  · rw [one_mul]
    apply mul_le_mul' _ hm
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hrate, show -η * (2 * (cutoff * (T.scale : ℝ))) = -(2 * η * cutoff) * (T.scale : ℝ) by ring]
    exact mul_le_mul_of_nonpos_left hsqrt (neg_nonpos.mpr (by positivity))

private theorem sampledUVPlanarPaint_norm_le (E : Finset CoefficientRgEdge)
    (X : CoefficientRgFiniteSource E) (e : HexVertex × HexVertex) :
    ‖∑ j : E, if torusFirstStepSourceEdge j.val = e then X j else 0‖ ≤ ‖X‖ := by
  by_cases h : ∃ j : E, torusFirstStepSourceEdge j.val = e
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
      exact norm_le_pi_norm X j
    · intro k _ hk
      exact ite_eq_right (fun he => hk (Subtype.ext (torusFirstStepSourceEdge_injective (he.trans hj.symm))))
    · simp
  · simp only [not_exists] at h
    simp [h]

private theorem sampledUVPaddedPatchEnvelope_le_of_bounds
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    {n t : ℕ} (S : SelectedPatchSupport n t) {q q' : ℝ} (hq : 0 ≤ q) (hqq : q ≤ q')
    {z z' : ℂ} (hz : ‖z‖ ≤ ‖z'‖)
    (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace) :
    firstStepFamilyPaddedPatchEnvelope D member S q z W B ≤
      firstStepFamilyPaddedPatchEnvelope D member S q' z' W B := by
  have hcost (k : HexCoord → ℂ) : 0 ≤ firstIntegrationExternalWeightedL1 C.externalExponent k :=
    tsum_nonneg fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hw : firstStepFamilyWhiteCost D member q ≤ firstStepFamilyWhiteCost D member q' :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqq (hcost _)) (Real.sqrt_nonneg _)
  have hb i : firstStepFamilyBlackCost D member S q i ≤ firstStepFamilyBlackCost D member S q' i :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqq (hcost _)) (Real.sqrt_nonneg _)
  unfold firstStepFamilyPaddedPatchEnvelope firstTreePaddedChoiceEnvelope firstNodeOccurrenceEnvelope
  simp only [firstNodeChoiceSum_eq, norm_div]
  have hw₀ i : 0 ≤ firstStepFamilyWhiteCost D member q + max 1 ‖W (selectedPatchFourierCoord (-S.white i))‖ :=
    add_nonneg (by unfold firstStepFamilyWhiteCost; exact mul_nonneg (mul_nonneg hq (hcost _)) (Real.sqrt_nonneg _))
      (zero_le_one.trans (le_max_left _ _))
  have hb₀ i : 0 ≤ firstStepFamilyBlackCost D member S q i + max 1 ‖B (firstNodePatchForm S D.weights i)‖ :=
    add_nonneg (by unfold firstStepFamilyBlackCost; exact div_nonneg (mul_nonneg hq (hcost _)) (Real.sqrt_nonneg _))
      (zero_le_one.trans (le_max_left _ _))
  have hwhite := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hw₀ i)
    (fun i _ => add_le_add_left hw (max 1 ‖W (selectedPatchFourierCoord (-S.white i))‖))
  have hblack := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hb₀ i)
    (fun i _ => add_le_add_left (hb i) (max 1 ‖B (firstNodePatchForm S D.weights i)‖))
  have hwhite₀ := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hw₀ i)
  have hblack₀ := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hb₀ i)
  refine mul_le_mul (div_le_div_of_nonneg_right hz (norm_nonneg _)) ?_
    (mul_nonneg hwhite₀ hblack₀) (div_nonneg (norm_nonneg _) (norm_nonneg _))
  exact mul_le_mul hwhite hblack hblack₀ (hwhite₀.trans hwhite)

set_option backward.isDefEq.respectTransparency false in
/-- The rooted budget for both physical planar tails on a common compact
numerical first-step family. The activity is saturated at one source
radius and pays for both the zero and nonzero input coefficients. Unlike
a count of all marks, the planar source multiplier uses injectivity of
the physical edge map and stays on a fixed amplitude disc.
Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPlanarReservedBudgets_of_spatialInputs
    {ι : Type*} {α : ι → Type} {C : ι → FirstStepFamilyConstants}
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {c P₀ d G E₀ a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E₀ a₀ M R) :
    ∃ a ρ δ : ℝ, 0 < a ∧ 0 < ρ ∧ 0 ≤ δ ∧
      ∃ L : ℕ+, ∃ packing : ι → Dimers.PlaneHoneycombMatching,
      ∀ᶠ β in atTop, let Fβ := F.slice β
      ∀ (hβ : β ∈ Fβ.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ Fβ.parameterRange)
        (Q : RGCoefficientSplitCertificate Fβ β hβ ξ hξ) (i : ι) (member : α i)
        (E : Finset CoefficientRgEdge) (q : ℝ), 0 ≤ q → q ≤ Real.exp 1 * c →
      let D := K i
      let input := firstSourceFiniteInputMap E
      let coeff := hmsosSampledUVPlanarInputCoefficient Q D.weights E
      let support := hmsosSampledUVPlanarInputSupport (E := E)
      ∃ (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
        (base : FirstSourceFiniteInput E → ℝ≥0∞),
      FirstStepFamilyGramRepresentation D.covariance D.weights member (3 * (C i).ordinaryMass) u W B ∧
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ ρ → ∀ p, coeff X p ≠ 0 →
        (selectedPatchMatrix (firstSourceCombinedData L (packing i) (input p)).2.2 D.weights).det ≠ 0) ∧
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ ρ → ∀ p,
        ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
          (firstSourceCombinedData L (packing i) (input p)).2.2 (2 * q) (coeff X p) W B) ≤ base p) ∧
      (∀ x, firstTreePatternSeries support
        (fun p => ENNReal.ofReal (Real.exp (a * (support p).card)) * (2 * base p))
        (fun y z => firstStepFamilyEndpointEdges D (2 * a)
          (firstTreePatchVertexEquiv y) (firstTreePatchVertexEquiv z)) x ≤ ENNReal.ofReal δ) := by
  obtain ⟨u, a, H, hu, ha, _, _, hH, L, packing, hthin, hrow, hinteraction⟩ :=
    coefficientRgSourceSpatialInteraction_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F h
  let v := P₀ / 32
  have hv : 0 < v := by dsimp only [v]; positivity [h.numerical.pressure_pos]
  let row := 8 * max 1 R
  have hrowpos : 0 < row := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  let ε := min (1 / 4) (v / (16 * (row + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  let cost := Real.exp (12 * a) * (6 * Real.exp (2 * v) * H ^ 2)
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  let ρ := min (6 * a) (min 1 (ε / (4 * (cost + 1))))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hρa : ρ ≤ 6 * a := min_le_left _ _
  have hρ₁ : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hcostρ : cost * ρ ≤ ε / 4 := by
    have he := (le_div_iff₀ (by positivity : 0 < 4 * (cost + 1))).mp
      ((min_le_right _ _).trans (min_le_right _ _) : ρ ≤ ε / (4 * (cost + 1)))
    nlinarith only [he, hρ.le]
  have hsmall : 4 * (row * ε / v) ≤ 1 / 2 := by
    have hgap : ε * (16 * (row + 1)) ≤ v :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hprod : row * ε ≤ v / 16 := by
      calc
        _ ≤ (row + 1) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
        _ ≤ _ := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
          ((show (row + 1) * ε * 16 = ε * (16 * (row + 1)) by ring).le.trans hgap)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hv).mpr
    linarith only [hprod, hv.le]
  have hsmall' : 4 * (ENNReal.ofReal row * ENNReal.ofReal ε / ENNReal.ofReal v) ≤ 2⁻¹ := by
    have hb := ENNReal.ofReal_le_ofReal hsmall
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos hv,
      ENNReal.ofReal_mul hrowpos.le, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
    norm_num at hb ⊢
    exact hb
  have hden : (2 : ℝ≥0∞)⁻¹ ≤
      1 - 4 * (ENNReal.ofReal row * ENNReal.ofReal ε / ENNReal.ofReal v) := by
    calc
      _ = (1 : ℝ≥0∞) - 2⁻¹ := by norm_num
      _ ≤ _ := tsub_le_tsub_left hsmall' 1
  refine ⟨a, ρ, 1, ha, hρ, zero_le_one, L, packing, ?_⟩
  filter_upwards [hinteraction (ε / 4) (by positivity)] with β hinteraction
  intro Fβ hβ ξ hξ Q i member E q hq hqc D input coeff support
  let twist : Fin 3 → ℂ := fun _ => 1
  let sat (_ : HexVertex × HexVertex) := (ρ : ℂ)
  let satFree (_ : FirstSourceEdge) := (ρ : ℂ)
  obtain ⟨W, B, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu member
  obtain ⟨hdet, hinter⟩ := hinteraction hβ ξ hξ Q i member W B hgram twist (by simp [twist])
  let s (p : FirstSourceFiniteInput E) := (support p).image firstTreePatchVertexEquiv
  let coeffSat := firstSourceCombinedCoefficient Q D.weights twist sat E satFree ∘ input
  let env p := firstStepFamilyPaddedPatchEnvelope D member
    (firstSourceCombinedData L (packing i) (input p)).2.2 (2 * Real.exp 1 * c) (coeffSat p) W B
  let base p := ENNReal.ofReal (env p)
  let major := firstStepFamilySourceCombinedSpatialActivity input L (packing i) D member a c coeffSat W B
  refine ⟨u, W, B, base, hgram, ?_, ?_, ?_⟩
  · intro X _ p hp
    let paint (e : HexVertex × HexVertex) :=
      ∑ j : E, if torusFirstStepSourceEdge j.val = e then X j else 0
    let free (e : FirstSourceEdge) := if h : e ∈ E then X ⟨e, h⟩ else 0
    change firstSourceCombinedCoefficient Q D.weights twist paint E free (input p) ≠ 0 at hp
    exact firstSourceCombinedCoefficient_active_det Q L (packing i) D.weights twist paint E free
      hdet (input p) hp
  · intro X hX p
    let paint (e : HexVertex × HexVertex) :=
      ∑ j : E, if torusFirstStepSourceEdge j.val = e then X j else 0
    let free (e : FirstSourceEdge) := if h : e ∈ E then X ⟨e, h⟩ else 0
    have hpaint e : ‖paint e‖ ≤ ρ := (sampledUVPlanarPaint_norm_le E X e).trans hX
    have hfree (e : FirstSourceEdge) (he : e ∈ E) : ‖free e‖ ≤ ρ := by
      simp only [free, dite_eq_left he]
      exact (norm_le_pi_norm X ⟨e, he⟩).trans hX
    have heq := firstSourceMixedMultiplier_mul_coefficient Q D.weights twist ρ hρ E paint free (input p)
    have hm := firstSourceMixedMultiplier_norm_le ρ hρ paint free E hpaint hfree p
    have hn : ‖coeff X p‖ ≤ ‖coeffSat p‖ := by
      change ‖firstSourceCombinedCoefficient Q D.weights twist paint E free (input p)‖ ≤ _
      rw [← heq, norm_mul]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_eq (one_mul _)
    exact ENNReal.ofReal_le_ofReal (sampledUVPaddedPatchEnvelope_le_of_bounds D member _
      (by positivity) (by linarith) hn W B)
  · intro x
    let η := ENNReal.ofReal v
    have hs : (fun p => firstTreePatchSupport (firstSourceCombinedData L (packing i) (input p)).2.2) = s := by
      funext p
      cases p with
      | inl p => exact firstTreeCanonicalInputData_support L (packing i) p
      | inr e => exact firstSourceFreePatch_support e.val
    have hsize (p : FirstSourceFiniteInput E) :
        ((support p).card : ℝ) = 2 * (rgPlanarPatternSize (firstSourceCombinedPattern (input p)) : ℝ) := by
      cases p with
      | inl p =>
        change ((rgPlanarPatternSupportFinset p.1).card : ℝ) = 2 * (rgPlanarPatternSize p.1 : ℝ)
        rw [rgPlanarPatternSupportFinset_card, Nat.cast_mul, Nat.cast_ofNat]
      | inr e =>
        change ((firstSourceFreeSupport e.val).card : ℝ) = 2 * (rgPlanarPatternSize (firstSourceFreePattern e.val) : ℝ)
        simp [firstSourceFreePattern_size, firstSourceFreeSupport_card]
    let reserve p := ENNReal.ofReal (Real.exp (a * (support p).card)) * (2 * base p)
    have hmono p : reserve p ≤ 2 * major p := by
      have henv := firstStepFamilyPaddedPatchEnvelope_nonneg D member
        (firstSourceCombinedData L (packing i) (input p)).2.2 (2 * Real.exp 1 * c)
        (by positivity [h.degree_nonneg]) (coeffSat p) W B
      dsimp only [reserve, base, major, firstStepFamilySourceCombinedSpatialActivity]
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply ENNReal.ofReal_le_ofReal
      rw [hsize, mul_comm]
      have hn : 0 ≤ (rgPlanarPatternSize (firstSourceCombinedPattern (input p)) : ℝ) :=
        Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ha.le hn])) henv
    have hsat : ∀ e, ‖sat e‖ ≤ 6 * a := by
      intro e
      simpa only [sat, Complex.norm_real, Real.norm_of_nonneg hρ.le] using hρa
    have hf (r : HexVertex) := firstStepFamilySourceSpatialFree_rooted_bound L (packing i)
      D member a c (3 * (C i).ordinaryMass) u v ρ h.degree_nonneg hv.le hρ.le hρ₁ W B hgram
      twist (by simp [twist]) E satFree
      (fun _ _ => by simp [satFree, Complex.norm_real, Real.norm_of_nonneg hρ.le]) r
    have hfreeCost := (firstStepFamilySourceFreeCost_le D member (2 * Real.exp 1 * c) u
      (by positivity [h.degree_nonneg]) hu).trans
        (pow_le_pow_left₀ (by unfold firstStepFamilyThinConstant; positivity
          [(C i).ordinaryMass_pos, (C i).externalMass_pos, h.degree_nonneg]) (hthin i) 2)
    have hmajor (r : HexVertex) :
        (∑' S : {S : Finset HexVertex // r ∈ S},
          firstTreeSupportActivity s major S.val * rootedTreeExpWeight η S.val) ≤ ENNReal.ofReal (ε / 2) := by
      have hs' : s = Sum.elim
          (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L (packing i) p).2.2)
          (fun e : E => firstTreePatchSupport (firstSourceFreePatch e.val)) := by
        rw [← hs]
        funext p
        cases p <;> rfl
      have hm' : major = Sum.elim
          (firstStepFamilySourceCombinedSpatialActivity (fun p => Sum.inl p) L (packing i) D member a c
            (fun p => rgPlanarPatternSourceMultiplier p.1 sat *
              firstTreeCanonicalInputCoefficient Q D.weights twist p) W B)
          (firstStepFamilySourceCombinedSpatialActivity (fun e : E => Sum.inr e.val) L (packing i) D member a c
            (fun e => firstSourceFreeCoefficient D.weights twist satFree e.val) W B) := by
        funext p
        cases p with
        | inl p => rfl
        | inr e =>
          simp [major, coeffSat, input, firstStepFamilySourceCombinedSpatialActivity,
            firstSourceCombinedCoefficient, firstSourceFiniteInputMap, e.property, Function.comp_def]
      rw [hs', hm', firstSourceSupportActivity_sum]
      simp_rw [add_mul, ENNReal.tsum_add]
      have hfree' := (hf r).trans (ENNReal.ofReal_le_ofReal (show
          Real.exp (12 * a) *
            (6 * Real.exp (2 * v) *
              firstStepFamilySourceFreeCost D member (2 * Real.exp 1 * c) (3 * (C i).ordinaryMass) u) * ρ ≤
            ε / 4 from (calc
        _ ≤ cost * ρ := by
          dsimp only [cost]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hfreeCost (by positivity)) (Real.exp_nonneg _)) hρ.le
        _ ≤ _ := hcostρ)))
      refine (add_le_add (hinter sat hsat r) hfree').trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have hroot (r : HexVertex) :
        (∑' S : {S : Finset HexVertex // r ∈ S},
          firstTreeSupportActivity s reserve S.val * rootedTreeExpWeight η S.val) ≤ ENNReal.ofReal ε := by
      calc
        _ ≤ ∑' S : {S : Finset HexVertex // r ∈ S},
            firstTreeSupportActivity s (fun p => 2 * major p) S.val * rootedTreeExpWeight η S.val :=
          ENNReal.tsum_le_tsum fun S => mul_le_mul' (firstSourceSupportActivity_mono _ hmono _) le_rfl
        _ = 2 * (∑' S : {S : Finset HexVertex // r ∈ S},
            firstTreeSupportActivity s major S.val * rootedTreeExpWeight η S.val) := by
          simp_rw [firstSourceSupportActivity_mul, mul_assoc, ENNReal.tsum_mul_left]
        _ ≤ 2 * ENNReal.ofReal (ε / 2) := mul_le_mul' le_rfl (hmajor r)
        _ = _ := by
          rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
    let edge := firstStepFamilyEndpointEdges D (2 * a)
    have hedge y : (∑' z, edge y z) ≤ ENNReal.ofReal row :=
      (hrow i y).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_max_right 1 R) (by norm_num)))
    have hbound := firstTreePatternSeries_bound s reserve edge v hv (ENNReal.ofReal row)
      (ENNReal.ofReal ε) hedge (fun r => by rw [← firstTreeSupportActivity_rooted_sum]; exact hroot r)
      (firstTreePatchVertexEquiv x)
    have hε' : ENNReal.ofReal ε ≤ (2 : ℝ≥0∞)⁻¹ := by
      have he : ε ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
      simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] using ENNReal.ofReal_le_ofReal he
    rw [firstTreePatternSeries_image, Equiv.symm_apply_apply] at hbound
    exact (hbound.trans (ENNReal.div_le_div hε' hden)).trans_eq (by
      rw [div_eq_mul_inv, inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), ENNReal.ofReal_one])

end TiltedIsing.Impl.Transfer

end
