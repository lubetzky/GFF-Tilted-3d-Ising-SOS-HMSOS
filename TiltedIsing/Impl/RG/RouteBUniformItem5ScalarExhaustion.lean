-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsOrdinaryUniformData
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidTrimCLM
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AdmissibleExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CommonPredecessors
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffCofinal
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ExhaustionEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ExteriorFieldLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProbeMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionBound
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionReadback
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionSuccessor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimOccurrenceLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PreparedInputLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SimultaneousExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumOccurrenceProduction
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearOccurrenceProduction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFieldRecenter
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SectorScale
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SingletonProductionLimit
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumAdmissible
import TiltedIsing.Impl.RG.JetKernelTruncation
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimExhaustion
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsWindows
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionStep
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible

/-! # Uniform exhaustion on the physical Item 5 chart -/

public section

open Classical Filter Topology
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The fixed trim on the moving ordinary masks converges coefficientwise
when the incoming field coefficients have a common summable weighted
majorant. The actual low window selects the columns and exhausts their
anchored tuples. The same proof uses either chart and a valid sampler. -/
private theorem physical_tendsto_item5FiniteOrdinaryTrim_of_coefficientMass
    :
    ∃ cap : ℝ, 0 < cap ∧
      ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
      ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ j b, 1 ≤ b → ∀ (U : Item5Cutoff → JetKernel D.p) (K : JetKernel D.p),
      let s := infraredScale D.shell (j + 1)
      let θ := Real.sqrt 2 * κ
      (∀ n l x, Tendsto (fun F => (U F).value n l x) Item5Cutoff.exhaustion (𝓝 (K.value n l x))) →
      (∃ B : (Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)) → ENNReal,
        (∑' i, B i) < ⊤ ∧ ∀ F i, (U F).coefficientNormMass θ b s i ≤ B i) →
      ∀ n l x, Tendsto (fun F : Item5Cutoff => (D.item5FiniteOrdinaryTrim F.1 j (U F)).value n l x)
        Item5Cutoff.exhaustion (𝓝 ((D.rem (j + 1) K).value n l x)) := by
  obtain ⟨cap, hcap, hL⟩ := physicalItem4_fixedTaylorRem_exists_clm
  refine ⟨cap, hcap, ?_⟩
  intro AD D
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  intro κ hκ hκcap j b hb U K s θ hlim ⟨B, hB, hdom⟩
  let cutoffNeBot := Item5Cutoff.exhaustion_neBot
  let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let Q : JetKernelTreeNormParameters := ⟨θ, b, s, zero_lt_one.trans_le hb, hs⟩
  let P : JetKernelTreeNormParameters := ⟨κ, b, s, zero_lt_one.trans_le hb, hs⟩
  obtain ⟨L, hL⟩ := hL hκ hκcap AD j (zero_lt_one.trans_le hb)
  let W (F : Item5Cutoff) := planeWindowMask (F.1.ordinary_closed j) (U F)
  have hW (F : Item5Cutoff) (i) : (W F).coefficientNormMass θ b s i ≤ B i := by
    simp only [JetKernel.coefficientNormMass, W, planeWindowMask]
    split
    · exact hdom F i
    · simp
  have hpoint (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      Tendsto (fun F => (W F).value n a x) Item5Cutoff.exhaustion (𝓝 (K.value n a x)) := by
    cases n with
    | zero =>
      have hz (A : JetKernel D.p) : A.value 0 a x = 0 := A.support 0 a (by omega) x
      simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)))
    | succ n =>
      have hmem := (tendsto_atTop.mp (Item5Cutoff.tendsto_ordinary j n)) {anchorFields x}
      apply (hlim (n + 1) a x).congr'
      filter_upwards [hmem] with F hF
      have hx := hF (Finset.mem_singleton_self (anchorFields x))
      simp only [W, planeWindowMask, planeWindowContains, hx, ite_true]
  have hK (i) : K.coefficientNormMass θ b s i ≤ B i := by
    have h : Tendsto (fun F => (W F).coefficientNormMass θ b s i) Item5Cutoff.exhaustion
        (𝓝 (K.coefficientNormMass θ b s i)) := by
      let c := ENNReal.ofReal (b ^ (i.1 + 2) * s ^ ((i.1 + 2 : ℝ) / 2 - 2)) *
        ((i.1 + 2).factorial : ENNReal)⁻¹
      have hc : c ≠ ⊤ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (by positivity))).ne
      change Tendsto (fun F => c * ENNReal.ofReal
        (‖(W F).value (i.1 + 2) i.2.1 i.2.2.val‖ *
          (s ^ jetWordOrder i.2.1 * jetPositionWeight θ s i.2.2.val)))
        Item5Cutoff.exhaustion (𝓝 (K.coefficientNormMass θ b s i))
      exact ((ENNReal.continuous_const_mul hc).continuousAt.tendsto.comp
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((hpoint (i.1 + 2) i.2.1 i.2.2.val).norm.mul_const _)))
    exact le_of_tendsto h (Eventually.of_forall fun F => hW F i)
  have hfinite (A : JetKernel D.p) (hA : ∀ i, A.coefficientNormMass θ b s i ≤ B i) :
      A.FiniteAt θ b s := by
    change A.normAt θ b s < ⊤
    rw [JetKernel.normAt_eq_coefficientMass]
    exact (ENNReal.tsum_le_tsum hA).trans_lt hB
  let V (F : Item5Cutoff) : JetKernelTreeFullSpace D.p Q := ⟨W F, hfinite _ (hW F)⟩
  let T : JetKernelTreeFullSpace D.p Q := ⟨K, hfinite _ hK⟩
  have hV : Tendsto V Item5Cutoff.exhaustion (𝓝 T) :=
    tendsto_fullSpace_of_coefficientMass_domination Q V T B hB hW (fun i => hpoint _ _ _)
  intro n a x
  rcases n with _ | _ | n
  · have hz (A : JetKernel D.p) : A.value 0 a x = 0 := A.support 0 a (by omega) x
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)))
  · have hz (A : JetKernel D.p) : A.value 1 a x = 0 := A.support 1 a (by omega) x
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)))
  · have ht := ((jetKernelTreeFullCoefficientCLM P n a x).continuous.tendsto (L T)).comp
        ((L.continuous.tendsto T).comp hV)
    have ht' : Tendsto (fun F => (D.rem (j + 1) (W F)).value (n + 2) a x)
        Item5Cutoff.exhaustion (𝓝 ((D.rem (j + 1) K).value (n + 2) a x)) := by
      change Tendsto (fun F => (L (V F)).val.value (n + 2) a x) Item5Cutoff.exhaustion
        (𝓝 ((L T).val.value (n + 2) a x)) at ht
      simp only [hL, V, T] at ht
      exact ht
    have hcarry (A : Item5Cutoff → JetKernel D.p)
        (h : Tendsto (fun F => (A F).value (n + 2) a x) Item5Cutoff.exhaustion
          (𝓝 (K.value (n + 2) a x))) :
        Tendsto (fun F => (A F).retainIrrelevant.value (n + 2) a x) Item5Cutoff.exhaustion
          (𝓝 (K.retainIrrelevant.value (n + 2) a x)) := by
      by_cases ha : jetIrrelevantWord a
      · simpa only [JetKernel.retainIrrelevant, ite_eq_left ha] using h
      · simpa only [JetKernel.retainIrrelevant, ite_eq_right ha] using tendsto_const_nhds (x := (0 : ℂ))
    convert ((hcarry U (hlim _ _ _)).add (ht'.sub (hcarry W (hpoint _ _ _)))) using 1
    · funext F
      unfold KernelChart.item5FiniteOrdinaryTrim
      simp only [W, JetKernel.add, JetKernel.smul]
      ring
    · congr 1
      ring

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- On either chart, convergence to the canonical untrimmed shell output
implies convergence of the next ordinary recursive remainder on the
original common cutoffs. The only domination input is the pretrim mass
of the original ordinary occurrences. -/
private theorem physical_tendsto_centeredOrdinary_succ_of_fieldLimit_and_cutoffMass
    :
    ∃ rate : ℝ, 0 < rate ∧
      ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
      ∀ κ : ℝ, 0 < κ → κ ≤ rate →
      ∀ j b, 1 ≤ b → ∀ (B : Item5PrimitivePrefix D) (cap : ENNReal), cap < ⊤ →
      let H : Hist j := fun i => B.history i.val
      let U (F : Item5Cutoff) := (B.centeredPrefix F.1 j).ordinaryField (j := j)
        H (B.source j) (F.1.lattice j) (B.paired j)
      let K := (jetKernelCanonicalIntegration (fun _ => B.paired j)).integration j
        (D.input H (B.ordinaryPrefix j))
      (∀ n l x, Tendsto (fun F => (U F).value n l x) Item5Cutoff.exhaustion
        (𝓝 (K.value n l x))) →
      (∀ F : Item5Cutoff,
        Item5OrdinaryRow.mass (fun r =>
          (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
          κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) ≤ cap) →
      ∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 (j + 1)).ordinary.value n l x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder (j + 1)).value n l x)) := by
  obtain ⟨rate, hrate, hTrim⟩ := physical_tendsto_item5FiniteOrdinaryTrim_of_coefficientMass
  refine ⟨rate, hrate, ?_⟩
  intro AD D
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  intro κ hκ hκrate j b hb B cap hcap H U K hfield hmass n l x
  exact hTrim AD κ hκ hκrate j b hb U K hfield
    (B.exists_centeredOrdinaryField_coefficientMass_majorant_of_cutoffMass
      hValid j κ b hκ.le hcap hmass) n l x

/-- With the signed centered production read identified at every
ordinary coefficient, the same recursive shell advances the ordinary
exhaustion. Its mass hypothesis uses the whole original field family
and controls both the fixed-coordinate Wick sums and the moving trim. -/
private theorem physical_tendsto_centeredOrdinary_succ_of_centeredFieldLimit_eq
    :
    ∃ rate : ℝ, 0 < rate ∧
      ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
      ∀ κ : ℝ, 0 < κ → κ ≤ rate →
      ∀ j b, 1 ≤ b → ∀ (B : Item5PrimitivePrefix D) (cap : ENNReal), cap < ⊤ →
      let H : Hist j := fun i => B.history i.val
      let K := (jetKernelCanonicalIntegration (fun _ => B.paired j)).integration j
        (D.input H (B.ordinaryPrefix j))
      (∀ n l x, B.centeredFieldLimit j ⟨[], n + 2, l, x⟩ = K.value (n + 2) l x) →
      (∀ F : Item5Cutoff,
        Item5OrdinaryRow.mass (fun r =>
          (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
          κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) ≤ cap) →
      (∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n l x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n l x))) →
      (∀ f n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f n l x)
        Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f n l x))) →
      ∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 (j + 1)).ordinary.value n l x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder (j + 1)).value n l x)) := by
  obtain ⟨rate, hrate, hTrim⟩ := physical_tendsto_centeredOrdinary_succ_of_fieldLimit_and_cutoffMass
  refine ⟨rate, hrate, ?_⟩
  intro AD D
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  intro κ hκ hκrate j b hb B cap hcap H K hident hmass ho hs
  refine hTrim AD κ hκ hκrate j b hb B cap hcap ?_ hmass
  intro n a x
  rcases n with _ | _ | n
  · have hz (A : JetKernel D.p) : A.value 0 a x = 0 := A.support 0 a (by omega) x
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)))
  · have hz (A : JetKernel D.p) : A.value 1 a x = 0 := A.support 1 a (by omega) x
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)))
  · obtain ⟨C, hC, hF⟩ := B.exists_ordinaryFieldRows_cutoffMass_le_of_pretrimMass
      j n a x κ b (zero_lt_one.trans_le hb) hcap hmass
    have h := B.tendsto_untrimmed_of_cutoffMass_and_predecessorLimits
      hValid j ⟨[], n + 2, a, x⟩ (by change n + 2 ≠ 0; omega) hC hF ho hs
    rw [hident n a x] at h
    exact h

/-- At each shell on either chart, the original ordinary remainder and
pretrim cutoff masses advance the ordinary production limit. The induction
uses the preceding ordinary and sourced coefficient limits on the same
filter and obtains the incoming ordinary norm from its own cutoff mass. -/
private theorem physical_tendsto_centeredOrdinary_succ_of_cutoffMass
    :
    ∃ rate : ℝ, 0 < rate ∧
      ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
      ∀ κ : ℝ, 0 < κ → κ ≤ rate →
      ∀ j b, 1 ≤ b → ∀ (B : Item5PrimitivePrefix D) (τ : ℝ), 0 ≤ τ →
      ∀ remCap fieldCap : ENNReal, remCap < ⊤ → fieldCap < ⊤ →
      let s := infraredScale D.shell j
      (D.loc = .sine → j ≠ 0 → ∃ c₁ cΓ R,
        Nonempty (SineBranchShellControl (B.paired j) κ s c₁ cΓ R)) →
      (∀ F : Item5Cutoff, Item5OrdinaryRow.mass (fun r =>
        (B.addressRemainder j r.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True))) κ b s s ≤ remCap) →
      (∀ F : Item5Cutoff, Item5OrdinaryRow.mass (fun r =>
        (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
          κ b s (infraredScale D.shell (j + 1)) ≤ fieldCap) →
      (∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n l x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n l x))) →
      (∀ f n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f n l x)
        Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f n l x))) →
      ∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 (j + 1)).ordinary.value n l x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder (j + 1)).value n l x)) := by
  obtain ⟨rate, hrate, hstep⟩ := physical_tendsto_centeredOrdinary_succ_of_centeredFieldLimit_eq
  refine ⟨rate, hrate, ?_⟩
  intro AD D
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  intro κ hκ hκrate j b hb B τ hτ remCap fieldCap hremCap hfieldCap s hShell hrem hfield ho hs
  have hO := (B.ordinaryRemainder_joinedNorm_le_of_cutoffMass_and_limits hValid j κ b τ hτ
    ho hrem).trans_lt hremCap
  obtain ⟨c₁, cΓ, R, hS⟩ :
      ∃ c₁ cΓ R, D.loc = .sine → j ≠ 0 →
        Nonempty (SineBranchShellControl (B.paired j) κ s c₁ cΓ R) := by
    by_cases h : D.loc = .sine ∧ j ≠ 0
    · obtain ⟨c₁, cΓ, R, S⟩ := hShell h.1 h.2
      exact ⟨c₁, cΓ, R, fun _ _ => S⟩
    · exact ⟨0, 0, 0, fun hD hj => (h ⟨hD, hj⟩).elim⟩
  refine hstep AD κ hκ hκrate j b hb B fieldCap hfieldCap ?_ hfield ho hs
  intro n l x
  obtain ⟨C, hC, hF⟩ := B.exists_ordinaryFieldRows_cutoffMass_le_of_pretrimMass j n l x κ b
    (zero_lt_one.trans_le hb) hfieldCap hfield
  exact (B.centeredFieldLimit_nil_eq_orderedField_of_cutoffMass hValid j l x hS hκ.le
    (zero_lt_one.trans_le hb) hO hC hF ho hs).trans
    (congrFun (congrFun (congrFun (B.orderedField_nil_eq_ordinaryIntegration j) (n + 2)) l) x)

/-- A single shell induction advances the ordinary and sourced production
limits on the original cutoff filter. Its input is the one-sided
occurrence bounds through the observed depth, with the field and trim
envelopes evaluated at the same predecessors. -/
private theorem physical_tendsto_centeredPrefix_of_occurrenceEnvelopes
    :
    ∃ rate : ℝ, 0 < rate ∧
      ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
      ∀ κ : ℝ, 0 < κ → κ ≤ rate →
      ∀ b, 1 ≤ b → ∀ (B : Item5PrimitivePrefix D) (τ : ℝ), 0 ≤ τ → ∀ J,
      ∀ (O A L : ℕ → ENNReal) (C W : ℕ → ℕ → ENNReal),
      (∀ j ≤ J, O j < ⊤) → (∀ j ≤ J, A j < ⊤) → (∀ j ≤ J, L j < ⊤) →
      (∀ j ≤ J, ∀ m, C j m < ⊤) → (∀ j ≤ J, ∀ m, W j m < ⊤) →
      let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
      (∀ j ≤ J, D.loc = .sine → j ≠ 0 → ∃ c₁ cΓ R,
        Nonempty (SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R)) →
      (∀ j ≤ J, ∀ F : Item5Cutoff, Item5OrdinaryRow.mass (fun r =>
        (B.addressRemainder j r.slot).cutoffMass F weight)
          κ b (infraredScale D.shell j) (infraredScale D.shell j) ≤ O j) →
      (∀ j ≤ J, ∀ F : Item5Cutoff, Item5OrdinaryRow.mass (fun r =>
        (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
          κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) ≤ A j) →
      (∀ j ≤ J, ∀ m F, Env (item5RelativeOccurrenceRow (B.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder B j m) F weight κ b
        (infraredScale D.shell j) (infraredScale D.shell j)) (C j m)) →
      (∀ j ≤ J, ∀ m F, Env (item5RelativeOccurrenceRow
        (fun p => B.addressFieldRows j p (B.addressRemainder j))
        (B.fieldRowsTransport j m) F weight κ b
        (infraredScale D.shell j) (infraredScale D.shell (j + 1))) (W j m)) →
      (∀ j ≤ J, let A (p : Item5RemainderSlot) := B.addressField j p (B.addressRemainder j)
        let T : Item5RelativeOccurrenceTransport A := fun _ u r =>
          (B.translateField j u (B.translateRemainder u j) (r.atAnchor 0)).trans
            (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
        ∀ F, Env (item5RelativeOccurrenceRow A (T 0) F weight κ b
          (infraredScale D.shell j) (infraredScale D.shell (j + 1))) (L j)) →
      ∀ j ≤ J + 1,
        (∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n l x)
          Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n l x))) ∧
        (∀ e n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source e n l x)
          Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j e n l x))) := by
  obtain ⟨rate, hrate, hOrdinary⟩ := physical_tendsto_centeredOrdinary_succ_of_cutoffMass
  refine ⟨rate, hrate, ?_⟩
  intro AD D
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  intro κ hκ hκrate b hb B τ hτ J O A L C W hO hA hL hC hW weight hShell hOrd hField
    hRem hRows hCarry j
  induction j with
  | zero =>
    intro _
    exact ⟨fun _ _ _ => tendsto_const_nhds, fun _ _ _ _ => tendsto_const_nhds⟩
  | succ j ih =>
    intro hj
    have hj' : j ≤ J := Nat.le_of_succ_le_succ hj
    obtain ⟨ho, hs⟩ := ih (hj'.trans (Nat.le_succ _))
    refine ⟨hOrdinary AD κ hκ hκrate j b hb B τ hτ (O j) (A j) (hO j hj') (hA j hj')
      (hShell j hj') (hOrd j hj') (hField j hj') ho hs, ?_⟩
    have hNorm := (B.ordinaryRemainder_joinedNorm_le_of_cutoffMass_and_limits hValid j κ b τ hτ
      ho (hOrd j hj')).trans_lt (hO j hj')
    obtain ⟨c₁, cΓ, R, hS⟩ :
        ∃ c₁ cΓ R, D.loc = .sine → j ≠ 0 →
          Nonempty (SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R) := by
      by_cases h : D.loc = .sine ∧ j ≠ 0
      · obtain ⟨c₁, cΓ, R, S⟩ := hShell j hj' h.1 h.2
        exact ⟨c₁, cΓ, R, fun _ _ => S⟩
      · exact ⟨0, 0, 0, fun hD hj => (h ⟨hD, hj⟩).elim⟩
    intro e n l x
    change Tendsto (fun F : Item5Cutoff =>
      Item5Observation.finite B F.1 F.2 j (.remainder e n l x))
      Item5Cutoff.exhaustion (𝓝 (Item5Observation.production B j (.remainder e n l x)))
    rcases e with ⟨e, f⟩
    cases f with
    | nil =>
      have hscale : infraredScale D.shell (j + 1) ≤ infraredScale D.shell j := by
        rw [infraredScale_succ]
        have hs₀ : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
        linarith
      exact B.tendsto_singletonRemainder_of_fieldLimit_and_occurrenceEnvelopes j hValid
        e κ b (infraredScale D.shell j) hκ (zero_lt_one.trans_le hb) hscale hτ (hL j hj') (hCarry j hj')
        (B.tendsto_singletonField_of_predecessorEnvelopes hValid j e hκ.le (zero_lt_one.trans_le hb)
          hτ (hC j hj' 0) (hW j hj' 0) hS ho hs hNorm (hRem j hj' 0) (hRows j hj' 0)) n l x
    | cons f fs =>
      by_cases hn : n < 2
      · exact tendsto_const_nhds.congr fun F =>
          (Item5Observation.finiteRemainder_eq_production_of_degree_lt_two
            B F j (e, f :: fs) hn l x).symm
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 :=
          ⟨n - 2, (Nat.sub_add_cancel (Nat.le_of_not_gt hn)).symm⟩
        apply Item5Observation.tendsto_finiteRemainder_of_fieldLimit B j (e, f :: fs)
          (List.cons_ne_nil f fs) (k + 2) l x
        exact (B.tendsto_field_and_hasSum_of_occurrenceEnvelopes hValid j (e, f :: fs) l x
          hκ.le (zero_lt_one.trans_le hb) hτ hS ho hs hNorm (C j) (fun m _ => hC j hj' m)
          (fun m _ => hRem j hj' m) (hW j hj' (f :: fs).length) (hRows j hj' (f :: fs).length)).1

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The common predecessor estimates supply the pretrim bounds required
by simultaneous exhaustion on the original cutoffs. The same proof
covers arbitrary positive order and keeps each complete Wick occurrence
on its production carrier. -/
theorem physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors
    :
    ∃ rate : ℝ, 0 < rate ∧
    ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
    ∀ {κ κ₀ τ b ε B₀ ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ} {J : ℕ}
      (P Q : Item5PrescribedExpansion D),
      0 < κ → κ ≤ rate → 0 ≤ τ → κ + 12 * τ ≤ κ₀ →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀ →
      1 ≤ b → 1 ≤ B₀ → 0 < c₁ → 0 < cΓ → 0 ≤ M → 0 < ρ → 0 ≤ Cs →
      0 ≤ δ → δ ≤ ε → 0 ≤ η → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      P.Admissible κ₀ (2 * b) ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κ₀ (2 * b) ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κ₀ (2 * b) ρ c₁ cΓ M η aIn a J →
      (∀ m, ∃ E ET S ST, 0 ≤ S ∧ 0 ≤ ST ∧
        Item5CommonPredecessorBounds D κ₀ ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ m E ET S ST) →
      let X := P.toPrimitive
      (∀ j ≤ J + 1,
        (∀ n l x, Tendsto (fun F : Item5Cutoff => (X.centeredPrefix F.1 j).ordinary.value n l x)
          Item5Cutoff.exhaustion (𝓝 ((X.ordinaryRemainder j).value n l x))) ∧
        (∀ e n l x, Tendsto (fun F : Item5Cutoff => (X.centeredPrefix F.1 j).source e n l x)
          Item5Cutoff.exhaustion (𝓝 (X.sourcePrefix j e n l x)))) ∧
      (∀ j ≤ J, ∀ e v w,
        Tendsto (fun F : Item5Cutoff => Item5Observation.finite X F.1 F.2 j (.bilinear e v w))
          Item5Cutoff.exhaustion (𝓝 (Item5Observation.production X j (.bilinear e v w)))) ∧
      (∀ j ≤ J, ∀ e : PosWord, ∀ K : ENNReal, K < ⊤ →
        (∀ F : Item5Cutoff, (X.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K) →
        Tendsto (fun F : Item5Cutoff => Item5Observation.finite X F.1 F.2 j (.scalar e))
          Item5Cutoff.exhaustion (𝓝 (Item5Observation.production X j (.scalar e)))) ∧
      (∀ j ≤ J, j ≠ 0 → ∀ e : PosWord, ∃ K : ENNReal, K < ⊤ ∧
        ∀ F : Item5Cutoff, (X.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K) := by
  obtain ⟨rate, hrate, exhaust⟩ := Item5PrimitivePrefix.physical_tendsto_centeredPrefix_of_occurrenceEnvelopes
  refine ⟨rate, hrate, ?_⟩
  intro AD D
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  intro κ κ₀ τ b ε B₀ ρ Cend Cz Cs c₁ cΓ M δ η aIn a J P Q hκ hκrate hτ hspace hline
    hb hB₀ h₁ hΓ hM hρ hCs hδ hδε hη hdegree hP hQ hDiff pred X
  have exhaust := exhaust AD
  choose E ET S ST hS hST pred using pred
  let tags : Set (Option ℕ) := ∅
  let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
  let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  let O := ENNReal.ofReal (B₀ * δ)
  let g (j : ℕ) := (2 : ℝ) ^ (η * (j : ℝ))
  let C (j m : ℕ) := ENNReal.ofReal (g j ^ (m + 1) * S m)
  have hTag (Z : Item5PrescribedExpansion D) : Z.OrdinaryEndpointBudget κ₀ (2 * b) J tags 0 :=
    ⟨fun h => (Set.notMem_empty _ h).elim, fun _ _ h => (Set.notMem_empty _ h).elim⟩
  have hside m j (hj : j ≤ J) F tag :=
    (pred m P Q J F tags hδ hδε le_rfl hη hP hQ hDiff (hTag P) (hTag Q)
      none j (Nat.zero_le j) hj tag).2.2.1 X (.inl rfl)
  have hOrd j (hj : j ≤ J) F :
      Item5OrdinaryRow.mass (fun r => (X.addressRemainder j r.slot).cutoffMass F weight)
        κ b (infraredScale D.shell j) (infraredScale D.shell j) ≤ O := by
    simpa only [w, keep, Bool.false_eq_true, false_implies, ite_false] using (hside 0 j hj F false).1
  have hC j (hj : j ≤ J) m F :
      Env (item5RelativeOccurrenceRow (X.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder X j m) F weight κ b
        (infraredScale D.shell j) (infraredScale D.shell j)) (C j m) := by
    simpa only [keep, Bool.false_eq_true, false_implies, ite_false, one_mul] using (hside m j hj F false).2
  obtain ⟨hδ₁, hsmall, hzδ, hU, hLam, _, _⟩ :=
    (pred 0 P Q J Item5Cutoff.empty tags hδ hδε le_rfl hη hP hQ hDiff (hTag P) (hTag Q)
      none 0 le_rfl (Nat.zero_le J) false).2.2.2
  let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
  have hUδ : U * δ ≤ 1 := (mul_le_mul_of_nonneg_right (max_le_max_left 1 (le_max_left ..)) hδ).trans hU
  have hLamδ : c₁ / cΓ * (U * δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (max_le_max_left 1 (le_max_left ..)) hδ) (div_nonneg h₁.le hΓ.le)).trans hLam
  have hBranch : c₁ / cΓ * ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right ..) hδ)
      (div_nonneg h₁.le hΓ.le)).trans hLamδ
  have hlamδ : c₁ / cΓ * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ (le_max_left 1 _))
      (div_nonneg h₁.le hΓ.le)).trans hLamδ
  have hbb : b ≤ 2 * b := by linarith
  have hb₀ := zero_le_one.trans hb
  have hA := P.ordinaryProductionPretrim_le_of_admissible_and_predecessor hP hκ.le hτ hspace hline
    hb hbb h₁ hΓ hδ hδ₁ hB₀ hsmall hzδ hdegree hBranch hOrd
  let A (j : ℕ) := if hj : j ≤ J then (hA j hj).choose else 0
  have hA₁ j (hj : j ≤ J) : A j < ⊤ := by simpa only [A, dite_eq_left hj] using (hA j hj).choose_spec.1
  have hA₂ j (hj : j ≤ J) (F : Item5Cutoff) : Item5OrdinaryRow.mass
      (fun r => (X.addressField j r.slot (X.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
      κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) ≤ A j := by
    simpa only [A, dite_eq_left hj] using (hA j hj).choose_spec.2 F
  let B (m : ℕ) := ∑ o ∈ Finset.range (m + 1), (S o + ST o)
  have hB m : 0 ≤ B m := Finset.sum_nonneg fun o _ => add_nonneg (hS o) (hST o)
  have hBS (m o : ℕ) (ho : o ≤ m) (tag : Bool) : (if tag then ST o else S o) ≤ B m := by
    have hh : S o + ST o ≤ B m := Finset.single_le_sum
      (f := fun k => S k + ST k) (fun k _ => add_nonneg (hS k) (hST k)) (Finset.mem_range.mpr (by omega))
    cases tag <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> linarith only [hh, hS o, hST o]
  choose W₀ _hW₀ first using fun m => sourceFieldRows_zero_env_of_admissible
    (Cend := Cend) hb h₁.le hΓ hM hρ hdegree m
  choose W₁ _hW₁ next using fun m => sourceFieldRows_positive_env_of_predecessors
    (D := D) (Cs := Cs) (M := M) hb h₁.le hΓ hM hCs (zero_le_one.trans hB₀) (hB m) hdegree m
  let W (j m : ℕ) := ENNReal.ofReal (if j = 0 then W₀ m else W₁ m * g j ^ (m + 1))
  have hW j (hj : j ≤ J) m F : Env (item5RelativeOccurrenceRow
      (fun p => X.addressFieldRows j p (X.addressRemainder j)) (X.fieldRowsTransport j m)
      F weight κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1))) (W j m) := by
    cases j with
    | zero =>
      have h := first m P J F tags hκ.le hτ hspace hline hbb hδ hδ₁ le_rfl hlamδ hP (hTag P) false
      simpa only [W, ite_true, keep, Bool.false_eq_true, false_implies, ite_false, mul_one] using h
    | succ j =>
      have h := next m P j J F tags hj hκ.le hτ hline hδ le_rfl hsmall hzδ hP (hTag P)
        hUδ hLamδ (fun tag => (hside 0 (j + 1) hj F tag).1) (fun o ho tag => ?_) false
      · simpa only [W, Nat.succ_ne_zero, ite_false, keep, Bool.false_eq_true, false_implies,
          mul_one] using h
      · exact ((hside o (j + 1) hj F tag).2).of_le (fun _ _ => le_rfl)
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hBS m o ho tag) (by positivity)))
  let localCap (j : ℕ) :=
    (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * (Cs * g j)))
  let L (j : ℕ) := 2 * C j 0 + (localCap j + W j 0)
  have hL j : L j < ⊤ := by
    apply ENNReal.add_lt_top.mpr
    refine ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, ENNReal.add_lt_top.mpr ⟨?_, ENNReal.ofReal_lt_top⟩⟩
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
  have hShell j (hj : j ≤ J) (hD : D.loc = .sine) (hj₀ : j ≠ 0) :
      ∃ c₁ cΓ R, Nonempty (SineBranchShellControl (X.paired j) κ (infraredScale D.shell j) c₁ cΓ R) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
    have hSmall : ‖(X.history (k + 1)).2‖ ≤ 1 / 96 :=
      (hP.2.2.2.2.2.2 (k + 1) hj).2.1.trans hsmall
    let ζ := 1 + (X.history (k + 1)).2
    have hζ : ζ ≠ 0 := by
      have h := norm_sub_le ζ (X.history (k + 1)).2
      rw [show ζ - (X.history (k + 1)).2 = 1 from add_sub_cancel_right .., norm_one] at h
      exact norm_ne_zero_iff.mp (by linarith only [h, hSmall])
    have hOld := (hP.2.2.2.2.2.2 (k + 1) hj).2.2.2.2
    have hPaired := D.item5ShellControl_rescale (k + 1)
      (D.item5ShellControl_positive_lowerRate k hκ.le (by linarith : κ ≤ κ₀) hOld) ζ hζ
    have hPair : X.paired (k + 1) = rescalePairing (P.oldPair (k + 1)) ζ := rfl
    exact ⟨‖ζ‖ * c₁, ‖ζ‖ * cΓ, M, by
      simpa only [KernelChart.item5ShellControl, hD, ← hPair] using hPaired⟩
  have hCarry j (hj : j ≤ J) :
      let A (p : Item5RemainderSlot) := X.addressField j p (X.addressRemainder j)
      let T : Item5RelativeOccurrenceTransport A := fun _ u r =>
        (X.translateField j u (X.translateRemainder u j) (r.atAnchor 0)).trans
          (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
      ∀ F, Env (item5RelativeOccurrenceRow A (T 0) F weight κ b
        (infraredScale D.shell j) (infraredScale D.shell (j + 1))) (L j) := by
    intro A T F
    have hζ := sine_inverse_le_two (X.history j).2 ((hP.2.2.2.2.2.2 j hj).2.1.trans hsmall)
    have hsource := (hP.2.2.2.2.2.2 j hj).2.2.2.1
    have h := X.addressField_production_env_of_predecessor_and_wick j 0 F τ (fun _ => True)
      hb₀ hζ hsource (hC j hj 0 F) (hW j hj 0 F)
    simpa only [L, localCap, and_true, ite_true] using h
  have hLimits := exhaust κ hκ hκrate b hb X τ hτ J (fun _ => O) A L C W
    (fun _ _ => ENNReal.ofReal_lt_top) hA₁ (fun j _ => hL j)
    (fun _ _ _ => ENNReal.ofReal_lt_top) (fun _ _ _ => ENNReal.ofReal_lt_top)
    hShell hOrd hA₂ hC hW hCarry
  have hSineAt j (hj : j ≤ J) :
      ∃ c₁' cΓ' R, D.loc = .sine → j ≠ 0 →
        Nonempty (SineBranchShellControl (X.paired j) κ (infraredScale D.shell j) c₁' cΓ' R) := by
    by_cases h : D.loc = .sine ∧ j ≠ 0
    · obtain ⟨a, b, r, h⟩ := hShell j hj h.1 h.2
      exact ⟨a, b, r, fun _ _ => h⟩
    · exact ⟨0, 0, 0, fun hD hj₀ => (h ⟨hD, hj₀⟩).elim⟩
  have hNorm j (hj : j ≤ J) :
      wickJoinedNormAt (X.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤ :=
    (X.ordinaryRemainder_joinedNorm_le_of_cutoffMass_and_limits hValid j κ b τ hτ
      (hLimits j (hj.trans (Nat.le_succ J))).1 (hOrd j hj)).trans_lt ENNReal.ofReal_lt_top
  have hStart : SourceTranslation D.p X.initial ∧
      item5EndpointMass (Item5Expansion.positiveWords X.initial) κ b
        (infraredScale D.shell 0) ρ ≤ ENNReal.ofReal Cend := by
    refine ⟨hP.2.2.2.2.1, ?_⟩
    apply le_trans _ hP.2.2.2.2.2.1
    unfold item5EndpointMass
    apply ENNReal.tsum_le_tsum
    intro m
    apply mul_le_mul_right
    exact ENNReal.tsum_le_tsum fun n => item5JointSectorMass_mono _ (by linarith) hb₀ hbb
      (div_pos D.shell.dStar.property (by positivity)) n m
  refine ⟨hLimits, ?_, ?_, ?_⟩
  · intro j hj e v w
    obtain ⟨ho, hs⟩ := hLimits j (hj.trans (Nat.le_succ J))
    obtain ⟨c₁', cΓ', R, hSine⟩ := hSineAt j hj
    exact X.tendsto_bilinearObservation_of_predecessorEnvelopes hValid j hP.1 e v w hκ.le
      (zero_lt_one.trans_le hb) hρ hτ ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top (fun _ => hStart) hSine ho hs (hNorm j hj) (hC j hj 0) (hW j hj 0)
  · intro j hj e K hK hMass
    obtain ⟨ho, hs⟩ := hLimits j (hj.trans (Nat.le_succ J))
    obtain ⟨c₁', cΓ', R, hSine⟩ := hSineAt j hj
    exact (X.tendsto_scalar_and_hasSum_of_occurrenceEnvelopes hValid j e hK hMass ho hs hκ.le
      (zero_lt_one.trans_le hb) hτ (fun hD hj₀ => (hSine hD hj₀).some) (hNorm j hj)
      (C j) (fun _ _ => ENNReal.ofReal_lt_top) (fun m _ => hC j hj m)).1
  · intro j hj hj₀ e
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
    have hActivity : (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_max_right ..) hδ).trans hUδ
    exact P.exists_vacuumCutoffMass_positive_le_of_admissible k J hj e hκ.le
      (by linarith only [hspace, hκ.le, hτ]) hτ hb h₁ hΓ hM (zero_le_one.trans hB₀)
      hδ hδ₁ hsmall hzδ (hdegree.trans (by norm_num)) hBranch hActivity hP
      (C (k + 1)) (fun _ => ENNReal.ofReal_lt_top) (hOrd (k + 1) hj) (hC (k + 1) hj)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

