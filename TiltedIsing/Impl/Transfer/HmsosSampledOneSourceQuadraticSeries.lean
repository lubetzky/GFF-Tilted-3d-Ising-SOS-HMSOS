-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceBranchingSum
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticReserve
import Mathlib.Tactic

/-! # Outgoing series of centered quadratic source columns -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- Sum the centered outgoing quadratic column over arities, marked slots,
complete degrees and all retained fibers. The complete-degree estimate
may use a different positive displacement reserve on each input column.
Its factor `2 / b ^ 2` and the input's extra position weight are both paid
before the arity sum, leaving a fixed constant times the ordinary 
input norm (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceQuadraticSeries_of_completeBlocks
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ cΓ lam B M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hsmall : lam * (M * O.dBeta) ≤ 1 / 2)
    (j : ℕ) (α : Fin 2 → JetLeg) (hα : jetWordOrder α = 0)
    (x : Fin 2 → ℤ × ℤ) (hx : x ≠ 0) :
    let s := infraredScale D.shell j
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let U := sourceRGRawWeightedCoordinateKernel κ ρ s ⟨0, α, x⟩
    let I := Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ
    let Q (z : I) := SourceRGBilinearOutgoingSector (r := z.1 + 1) z.2.2
    let valid (z : I) := z.2.2 z.2.1 = 2 ∧ ∀ l, 2 ≤ z.2.2 l ∧ Even (z.2.2 l)
    let a := (ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)
    let N := V.oneStepInputDegreeMass κ ρ s
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    (∀ b > 0,
      let mass := sourceRGChildMassTerm True (0 : Fin 2) κ s b U
      Summable mass →
      let P (n : ℕ) := if n = 2 then
        (s * (ρ * Real.sqrt s) ^ 2 / 2) * ((2 / b ^ 2) * ∑' y, mass y) else 0
      ∀ (z : I) (hz : valid z), Nonempty
        (SourceRGBilinearOutgoingBlock D j g ζ κ ρ z.2.2 z.2.1 hz.1
          (Function.update (fun _ => V.value) z.2.1 U)
          (B * (jetKernelOneStepCountedBranching z.2.2 a (Real.sqrt cΓ / ρ) lam *
            ∏ l, Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 P l (z.2.2 l))))) →
    ∃ raw : (z : {z : I // valid z}) → (q : Q z.val) →
        (Fin q.datum.external → JetLeg) → (Fin q.datum.external → ℤ × ℤ) → ℂ,
      (∀ (z : {z : I // valid z}) (q : Q z.val),
        SourceRGBilinearOutgoingRepresents D j g q.datum z.val.2.1
          (finCongr (by
            rw [q.datum.length]
            change 2 = z.val.2.2 z.val.2.1 - 2 + 2
            rw [z.property.1]))
          (Function.update (fun _ => V.value) z.val.2.1 U) (raw z q)) ∧
      let Fiber (z : {z : I // valid z}) := Σ q : Q z.val,
        (Fin (2 * q.orderExcess + 2) → JetLeg) × (Fin (2 * q.orderExcess + 2) → ℤ × ℤ)
      let F (u : Σ z : {z : I // valid z}, Fiber z) :=
        sourceRGBilinearOutgoingTerm (raw u.1 u.2.1) ζ κ ρ s u.2.1.orderExcess u.2.2
      Summable F ∧ (∑' u, F u) ≤ (2 * B * lam * M) * O.dBeta * (4 * Real.exp 1 * Real.sqrt 2) := by
  intro s g ζ V U I Q valid a N hV hVbound hblock
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨b, hb, hmass, hreserve⟩ :=
    sourceRGRawQuadraticColumn_markedMass_of_displacementReserve (κ := κ) hs hρ α hα x hx
  let mass := sourceRGChildMassTerm True (0 : Fin 2) κ s b U
  let p := (s * (ρ * Real.sqrt s) ^ 2 / 2) * ((2 / b ^ 2) * ∑' y, mass y)
  let P (n : ℕ) := if n = 2 then p else 0
  have hp : 0 ≤ p := by
    have hmass₀ : 0 ≤ ∑' y, mass y := tsum_nonneg fun y => by
      simp only [mass, sourceRGChildMassTerm, ite_true, jetPositionWeight]
      positivity
    dsimp only [p]
    positivity
  have hP n : 0 ≤ P n := by by_cases h : n = 2 <;> simp [P, h, hp]
  have hPs : Summable P :=
    summable_of_ne_finset_zero (s := {2}) fun _ hn =>
      ite_eq_right (fun h => hn (Finset.mem_singleton.mpr h))
  let count (z : I) := jetKernelOneStepCountedBranching z.2.2 a (Real.sqrt cΓ / ρ) lam *
    ∏ l, Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 P l (z.2.2 l)
  let block (z : {z : I // valid z}) :
      SourceRGBilinearOutgoingBlock D j g ζ κ ρ z.val.2.2 z.val.2.1 z.property.1
        (Function.update (fun _ => V.value) z.val.2.1 U) (B * count z.val) :=
    (hblock b hb hmass z.val z.property).some
  refine ⟨fun z => (block z).raw, fun z q => (block z).pairing q, ?_⟩
  intro Fiber F
  let X (z : I) := Σ h : PLift (valid z), Fiber ⟨z, h.down⟩
  let E : (Σ z : I, X z) ≃ (Σ z : {z : I // valid z}, Fiber z) :=
    { toFun := fun u => ⟨⟨u.1, u.2.1.down⟩, u.2.2⟩
      invFun := fun u => ⟨u.1.val, ⟨u.1.property⟩, u.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hF₀ (u) : 0 ≤ F u := by
    unfold F sourceRGBilinearOutgoingTerm sourceRGRawAnchoredRemainderWeight
      sourceRGRawRemainderWeight sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  let T (z : I) (y : X z) := (F (E ⟨z, y⟩) : ℂ)
  have hn (z : I) (y : X z) : ‖T z y‖ = F (E ⟨z, y⟩) :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (hF₀ _))
  have hcount z : 0 ≤ count z := by
    apply mul_nonneg
    · unfold jetKernelOneStepCountedBranching
      dsimp only [a]
      positivity
    · apply Finset.prod_nonneg
      intro l _
      by_cases hl : l = z.2.1
      · subst l
        rw [Function.update_self]
        exact hP _
      · rw [Function.update_of_ne hl]
        exact V.oneStepInputDegreeMass_nonneg κ ρ s _
  have htotal := hmsosSampledOneSourceBranchingSum_of_countedFiberMass
    O hcausal hnorm hnormSmall hρ hdegree hlam hB hsmall j P hP hPs hV hVbound X T (fun z => by
      simp only [hn]
      by_cases hz : valid z
      · let H : X z ≃ Fiber ⟨z, hz⟩ :=
          { toFun := fun y => y.2
            invFun := fun y => ⟨⟨hz⟩, y⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        let row (w : Fiber ⟨z, hz⟩) := F ⟨⟨z, hz⟩, w⟩
        have hsum : Summable row := (summable_sigma_of_nonneg
          (fun w : Fiber ⟨z, hz⟩ => hF₀ ⟨⟨z, hz⟩, w⟩)).mpr
            ⟨(block ⟨z, hz⟩).summable, Summable.of_finite⟩
        refine ⟨H.summable_iff.mpr hsum, ?_⟩
        calc
          (∑' y : X z, F (E ⟨z, y⟩)) = ∑' w : Fiber ⟨z, hz⟩, row w := H.tsum_eq row
          _ ≤ _ := by
            rw [Summable.tsum_sigma' (block ⟨z, hz⟩).summable hsum]
            exact (block ⟨z, hz⟩).mass_le
      · letI : IsEmpty (X z) := ⟨fun y => hz y.1.down⟩
        simpa only [tsum_empty] using
          (show Summable (fun y : X z => F (E ⟨z, y⟩)) ∧ 0 ≤ B * count z from
            ⟨Summable.of_finite, mul_nonneg hB (hcount z)⟩))
  simp only [hn] at htotal
  rw [← E.tsum_eq F]
  refine ⟨E.summable_iff.mp htotal.1, htotal.2.trans ?_⟩
  rw [show (∑' n, P n) = p from tsum_ite_eq _ _]
  exact mul_le_mul_of_nonneg_left hreserve (by
    have hd : 0 ≤ O.dBeta := by rw [O.dBeta_eq]; positivity [O.movingConstant_pos]
    have hMV : 0 ≤ M * O.dBeta := (by positivity : 0 ≤ (V.normAt κ ρ s).toReal).trans hVbound
    rw [mul_assoc (2 * B * lam) M O.dBeta]
    positivity)

end TiltedIsing.Impl.RG
