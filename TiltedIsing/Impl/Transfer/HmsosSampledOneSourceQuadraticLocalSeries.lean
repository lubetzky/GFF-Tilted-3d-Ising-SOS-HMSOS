-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalSeries
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticLocalCount
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticReserve
import Mathlib.Tactic

/-! # Summed centered local branching of a quadratic source column -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- Canonical occurrence selections and colors of a local output. -/
abbrev SourceRGRawQuadraticLocalFiber {r : ℕ} (d : Fin (r + 1) → ℕ) :=
  Σ e : {e // e ∈ sourceRGRawLocalRetained d},
    Σ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
      JetKernelOneStepColorFiber d e.val S

/-- The signed local term for a centered zero-jet quadratic input column.
Its position sum is taken with the signs intact before the absolute
sum over canonical color data (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGRawQuadraticLocalFiberTerm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) {r : ℕ} (d : Fin (r + 1) → ℕ)
    (root : Fin (r + 1)) (hroot : d root = 0) (label : Fin 2 → Fin 4)
    (v : SourceRGRawQuadraticLocalFiber d) : ℂ :=
  let z := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d v.1.val v.2.1 v.2.2
  let order : Fin 2 ≃ Fin (z.family.words root).length :=
    finCongr ((by rw [hroot, zero_add] : d root + 2 = 2).symm.trans (z.length root).symm)
  let W := Function.update (fun _ => V) root U
  let K := Function.update (sourceRGRawMaskedInput z.family z.mask W) root
    (sourceRGRawPhysicalBilinearWord z root order W)
  let deg : z.external = 2 := z.external_eq.trans (Finset.mem_filter.mp v.1.property).2
  ((r + 1).factorial : ℂ)⁻¹ *
    (ζ⁻¹ * ∑' x, jetKernelOneStepAlternatingContraction (q := z.pairs) (n := z.external)
      z.family g.value K (fun l => (label (Fin.cast deg l), JetMultiIndex.zero)) x)

set_option backward.isDefEq.respectTransparency false in
/-- The centered quadratic column has a summable signed local branching
readout at the causal shell. The ordinary endpoint factor is the actual
 mass, and the choice of the auxiliary displacement exponent is
internal to the proof. The final column bound depends only on the common
shell bounds and source degree weight (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceQuadraticLocalSeries_of_rows
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ C M R L : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (max C c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hL : 1 ≤ L)
    (α : Fin 2 → JetLeg) (hα : jetWordOrder α = 0)
    (x : Fin 2 → ℤ × ℤ) (hx : x ≠ 0) (label : Fin 2 → Fin 4) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let U := sourceRGRawWeightedCoordinateKernel κ ρ s ⟨0, α, x⟩
    ∀ (G : JetKernelTreeShellControl g κ s c₁ cΓ), s ≤ 1 →
    R ≤ L * s → G.HasDisplacementBound R →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    (∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
      (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (root : Fin (r + 1)) (pivot : (v : Fin (r + 1)) → Fin (a.words v).length)
      (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
      (v : {v : Fin (r + 1) // v ≠ root}) (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow (sourceRGRescaledPairing g s) κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let I := Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ
    let X (z : I) := SourceRGRawQuadraticLocalFiber (fun i => z.2.2 i - 2)
    let valid (z : I) := z.2.2 z.2.1 = 2 ∧ ∀ i, 2 ≤ z.2.2 i ∧ Even (z.2.2 i)
    let T (z : I) (v : X z) :=
      if h : valid z then
        sourceRGRawQuadraticLocalFiberTerm g ζ V.value U (fun i => z.2.2 i - 2)
          z.2.1 (by rw [h.1]) label v
      else 0
    Summable (fun v : Σ z, X z => ‖T v.1 v.2‖) ∧
    (∑' v : Σ z, X z, ‖T v.1 v.2‖) ≤
      (2 * (2 * L ^ 4 * (4 * L + 2) / ρ ^ 2) * (max C c₁ / cΓ) * M) * O.dBeta *
        (4 * Real.exp 1 * Real.sqrt 2) := by
  intro s ζ g V U G hs₁ hRL hD hV hVbound hRows I X valid T
  let B := 2 * L ^ 4 * (4 * L + 2) / ρ ^ 2
  let lam := max C c₁ / cΓ
  have hlam : 0 ≤ lam := div_nonneg (hC.trans (le_max_left _ _)) G.gram_pos.le
  have hB : 0 ≤ B := by dsimp only [B]; positivity [zero_le_one.trans hL]
  obtain ⟨b, hb, hmass, hreserve⟩ :=
    sourceRGRawQuadraticColumn_markedMass_of_displacementReserve (κ := κ) G.scale_pos hρ α hα x hx
  let P (n : ℕ) := if n = 2 then (s * (ρ * Real.sqrt s) ^ 2 / 2) *
    ((2 / b ^ 2) * ∑' y, sourceRGChildMassTerm True (0 : Fin 2) κ s b U y) else 0
  have hP n : 0 ≤ P n := by
    have hsum : 0 ≤ ∑' y, sourceRGChildMassTerm True (0 : Fin 2) κ s b U y := tsum_nonneg fun _ => by
      simp only [sourceRGChildMassTerm, ite_true, jetPositionWeight]
      positivity
    unfold P
    split_ifs <;> positivity [G.scale_pos]
  have hPs : Summable P := summable_of_ne_finset_zero (s := {2}) fun n hn =>
    ite_eq_right fun h => hn (Finset.mem_singleton.mpr h)
  obtain ⟨hsum, hle⟩ := hmsosSampledOneSourceBranchingSum_of_countedFiberMass
    O hcausal hnorm hnormSmall hρ hdegree hlam hB hsmall j P hP hPs hV hVbound X T (fun z => by
      refine ⟨Summable.of_finite, ?_⟩
      by_cases hz : valid z
      · let d i := z.2.2 i - 2
        let root := z.2.1
        let W := Function.update (fun _ : Fin (z.1 + 2) => V.value) root U
        let F i := sourceRGChildMassTerm (i = root) (0 : Fin (d i + 2)) κ s b (W i)
        have hd i : d i + 2 = z.2.2 i := Nat.sub_add_cancel (hz.2 i).1
        have hr : d root = 0 := by dsimp only [d, root]; rw [hz.1]
        have htrans i (hi : i ≠ root) a y t :
            ‖W i (d i + 2) a (fun l => y l + t)‖ = ‖W i (d i + 2) a y‖ := by
          rw [show W i = V.value from Function.update_of_ne hi ..]
          exact V.norm_translate _ a y t
        have hF i : Summable (F i) := by
          by_cases hi : i = root
          · subst i
            have hh (n : ℕ) (hn : n = 0) :
                Summable (sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s b U) := by
              subst n
              exact hmass
            simpa only [F, W, Function.update_self, eq_self] using hh (d root) hr
          · simpa only [F, W, Function.update_of_ne hi, hi] using
              (sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ G.scale_pos b (d i) 0).1
        have hF₀ i : 0 ≤ ∑' y, F i y := tsum_nonneg fun _ => by
          dsimp only [F, sourceRGChildMassTerm, jetPositionWeight]
          split_ifs <;> positivity
        let E := sourceRGRawLocalRetained d
        let q (e : Fin (z.1 + 2) → ℕ) := ((∑ i, (d i + 2)) - ∑ i, e i) / 2
        have hE e (he : e ∈ E) : (∀ i, e i ≤ d i + 2) ∧ (∑ i, e i) = 2 ∧
            (∑ i, (d i + 2)) = 2 * q e + 2 ∧ z.1 + 1 ≤ q e := by
          obtain ⟨hret, h₂⟩ := Finset.mem_filter.mp he
          obtain ⟨hle, hretEq, htot, hq⟩ := sourceRGBilinearOutgoingRetained_spec
            (fun i => (hd i).symm ▸ (hz.2 i).2) hret
          refine ⟨hle, h₂, ?_, hq⟩
          exact htot.trans (congrArg (2 * q e + ·) (hretEq.symm.trans h₂))
        rw [tsum_fintype]
        simp only [T, dite_eq_left hz]
        change (∑ v : SourceRGRawQuadraticLocalFiber d,
          ‖sourceRGRawQuadraticLocalFiberTerm g ζ V.value U d root hr label v‖) ≤ _
        simp_rw [SourceRGRawQuadraticLocalFiber, Fintype.sum_sigma]
        let majorant (e : Fin (z.1 + 2) → ℕ) :=
          (4 * ‖ζ⁻¹‖ / ((z.1 + 2).factorial : ℝ)) *
            ((∏ v, ((d v + 2).choose (e v) : ℝ)) *
              sourceRGLocalizedSelectionFactor d e s L c₁ cΓ C b * ∏ v, ∑' y, F v y)
        refine (Finset.sum_le_sum (g := fun e : E => majorant e) fun e _ => ?_).trans ?_
        · exact (sourceRGRawCenteredQuadraticLocal_retained_le_of_rows G hs₁ hC hb hR hL hRL hD
            d e root hr (hE e e.property).2.1 V.value ρ ⟨0, α, x⟩ hα ζ label htrans hF
            (fun S c h y v a u => hRows _ h root _ y v a u)).2
        · rw [← Finset.sum_subtype E (fun _ => Iff.rfl)]
          have hcount := sourceRGRawCenteredQuadraticLocal_selectionSum_le d E q hE
            (fun i => ∑' y, F i y) hF₀ (C := C) (b := b) ζ hρ G.scale_pos (zero_le_one.trans hL)
            G.gram_pos G.line_pos.le
          refine hcount.trans_eq ?_
          let A i := (ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ) * ∑' y, F i y
          let N := V.oneStepInputDegreeMass κ ρ s
          let a := (ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)
          let c := jetKernelOneStepCountedBranching z.2.2 a (Real.sqrt cΓ / ρ) lam
          have hroot (n : ℕ) (hn : n = 0) :
              (s * (2 / b ^ 2)) * ((ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ) *
                ∑' y, sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s b U y) = P 2 := by
            subst n
            simp only [P, ite_true, zero_add]
            norm_num [Nat.factorial] <;> ring
          have hA i : (if i = root then (s * (2 / b ^ 2)) * A i else A i) =
              Function.update (fun _ : Fin (z.1 + 2) => N) root P i (z.2.2 i) := by
            by_cases hi : i = root
            · subst i
              have hrootDegree : z.2.2 root = 2 := hz.1
              simpa only [A, F, W, Function.update_self, eq_self, ite_true, hrootDegree] using
                hroot (d root) hr
            · have h := sourceRGChildMassTerm_ordinary_weighted_of_finiteAt hV hρ G.scale_pos b
                (d i) ((hd i).symm ▸ (hz.2 i).2) 0
              simp only [A, F, W, Function.update_of_ne hi, hi, ite_false, N]
              rw [← hd i]
              simpa only [mul_pow] using h
          have hp :
              (s * (2 / b ^ 2)) * ∏ i, A i =
                ∏ i, Function.update (fun _ : Fin (z.1 + 2) => N) root P i (z.2.2 i) := by
            rw [← Finset.mul_prod_erase Finset.univ A (Finset.mem_univ root), ← mul_assoc]
            rw [← Finset.mul_prod_erase Finset.univ
              (fun i => Function.update (fun _ : Fin (z.1 + 2) => N) root P i (z.2.2 i))
              (Finset.mem_univ root)]
            rw [← hA root, ite_eq_left rfl]
            congr 1
            exact Finset.prod_congr rfl fun i hi =>
              (ite_eq_right (Finset.ne_of_mem_erase hi)).symm.trans (hA i)
          change B * (s * (2 / b ^ 2)) *
            (jetKernelOneStepCountedBranching (fun i => d i + 2) a (Real.sqrt cΓ / ρ) lam *
              ∏ i, A i) = B * (c * ∏ i,
                Function.update (fun _ : Fin (z.1 + 2) => N) root P i (z.2.2 i))
          rw [show (fun i => d i + 2) = z.2.2 by funext i; exact hd i, ← hp]
          dsimp only [c]
          ring
      · simp only [T, dite_eq_right hz, norm_zero, tsum_zero]
        apply mul_nonneg hB
        apply mul_nonneg
        · unfold jetKernelOneStepCountedBranching
          positivity
        · apply Finset.prod_nonneg
          intro i _
          by_cases hi : i = z.2.1
          · subst i
            rw [Function.update_self]
            exact hP _
          · rw [Function.update_of_ne hi]
            exact V.oneStepInputDegreeMass_nonneg κ ρ s _)
  refine ⟨hsum, hle.trans ?_⟩
  rw [show (∑' n, P n) = P 2 by exact tsum_ite_eq _ _]
  exact mul_le_mul_of_nonneg_left hreserve (by
    have hMV : 0 ≤ M * O.dBeta := (by positivity : 0 ≤ (V.normAt κ ρ s).toReal).trans hVbound
    rw [mul_assoc (2 * B * lam) M O.dBeta]
    positivity)

end TiltedIsing.Impl.RG
