-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTorusLift
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourceGridPlanar
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedWeightedTails
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalTail
import Mathlib.Tactic

/-! # Recombine the physical UV fibre estimates in the signed site chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The actual projected planar source part is the comparator for the
centred torus site row. The positive-degree comparison uses the regular
fibres and the three diameter-weighted tails on the common site chart.
The scalar row can retain its separate closed-disc comparison, and the
linear exterior rows vanish by charge balance
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem LastModeMovingCoordinates.sampledSourceSiteComparison_of_weightedFibres
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ}
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (raw : FirstTreeInputTupleIndex (FirstSourceFiniteInput E) → Finset FieldOccurrence → ℂ)
    (hRaw : ∀ U, HasSum (fun i => raw i U) (coefficientRgFirstStepSourcePart kernel A U))
    {q₀ : ℝ} (hq₀ : 0 < q₀) {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ⊤)
    (hMass : (∑' i, ∑' U, ENNReal.ofReal (q₀ ^ U.card * ‖raw i U‖)) ≤ B₀)
    {r b : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hb : 0 < b) (hdeg : 2 * b / ‖r‖ ≤ 1)
    (a cD : ℝ)
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) →
      ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hsymm : ∀ u v, edge u v = edge v u)
    {η δ K cr ct cp : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hcr : 0 < cr) (hct : 0 < ct) (hcp : 0 < cp) :
    let n := torusFirstStepSiteCount T
    let out := torusFirstStepImageSiteEquiv T
    let Γ := torusFirstStepModePeriodLattice T
    let V := hmsosSampledUVPlanarSiteSeed out y r (coefficientRgFirstStepSourcePart kernel A)
    let markOrbits := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let Aₜ := torusFirstStepProjectSources T E A
    let torus (i : HmsosSampledUVTorusTuple T E) U :=
      (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT cut.cutoff.weights cut S.family
          S.member y out U (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) i
    let project (V : Finset FieldOccurrence) :=
      V.image (out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex)
    let plane (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) U :=
      ∑' V : project ⁻¹' {U}, if V.val.card = (project V.val).card then
        hmsosSampledUVPlanarProjectionPhase out y r V.val * raw i V.val else 0
    let outputs := (Finset.univ : Finset (Finset (Fin (2 * n)))).filter (fun U => 2 ≤ U.card)
    let q := 2 * b / ‖r‖
    let support := torusFirstTreesInputSupport (T := T) (F := markOrbits)
    let marks := E.image (fun e => quotientHex (rgPeriodLattice T.basis) (torusFirstStepSourceEdge e).1)
    let leg x : ℝ≥0∞ := if x ∈ marks then 1 else 0
    let mass (i : HmsosSampledUVTorusTuple T E) :=
      (ENNReal.ofReal (((i.1 + 1 : ℕ) : ℝ) * E.card + 2) *
        firstTreePatternTupleWeight support activity edge i.2 *
        ∑ v, ∑ x ∈ support (i.2 v), leg x) / ((i.1 + 1).factorial : ℝ≥0∞)
    let regular := hmsosSampledUVRegularTorusSet T E a
    let embedded := hmsosSampledUVEmbeddedPlanarSet T E
    let small := hmsosSampledUVSmallPlanarSet T E a
    let fibre := hmsosSampledUVRegularProjection T E a
    let diameter U := Real.exp (cD * Real.sqrt
      (lastModeOutputDiameter Γ (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
    let weight U := q ^ U.card * diameter U
    let rate c := Real.exp (-c * Real.sqrt (T.scale : ℝ))
    let c := min cr (min ct cp)
    let B := K * (((E.card : ℝ) / η + 2) * (δ * E.card)) + 3
    Summable (fun i => ‖torus i ∅‖) →
    (∀ x, firstTreePatternSeries support
      (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p)
      edge x ≤ ENNReal.ofReal δ) →
    (∀ i : regular, (∑ U ∈ outputs, ENNReal.ofReal (diameter U) *
      ENNReal.ofReal ‖torus i.val U - ∑' j : fibre ⁻¹' {i}, plane j.val.val.val U‖) ≤
        ENNReal.ofReal (K * rate cr) * mass i.val) →
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' i : ↥(regularᶜ), ENNReal.ofReal ‖torus i.val U‖) ≤ ENNReal.ofReal (rate ct) →
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' i : {i : embedded // i.val ∉ small}, ENNReal.ofReal ‖plane i.val.val U‖) ≤
      ENNReal.ofReal (rate cp) →
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' i : ↥(embeddedᶜ), ENNReal.ofReal ‖plane i.val U‖) ≤ ENNReal.ofReal (rate cp) →
    0 < c ∧ (∀ U, Summable (fun i => ‖torus i U‖)) ∧
      (∑ U ∈ outputs, weight U * ‖(∑' i, torus i U) - (monomialBasis n).coord U V‖) ≤ rate c * B := by
  intro n out Γ V markOrbits Aₜ torus project plane outputs q support marks leg mass regular embedded
    small fibre diameter weight rate c B hscalar hroot hlocal htorus homit hcollision
  have hq : 0 < q := div_pos (mul_pos (by norm_num) hb) (norm_pos_iff.mpr hr.ne')
  have hql : q ≤ 1 := hdeg
  have hp (U : Finset (Fin (2 * n))) : Summable (fun i => ‖plane i U‖) ∧
      (monomialBasis n).coord U V = ∑' i, plane i U :=
    hmsosSampledUVPlanarSiteSeed_coordinate_of_hasSum out y (c := r) (by rwa [abs_of_pos hr])
      raw _ hRaw hq₀ hB₀ hMass U
  obtain ⟨hc, ht, hm⟩ := hmsosSampledUVSeedSummedDefect_le_of_diameterRegular_and_weightedTails
    E a out outputs torus plane hq hql cD activity edge hsymm hη hδ hK hcr hct hcp
    hroot hlocal (fun U _ => (hp U).1) htorus homit hcollision
  refine ⟨hc, ?_, ?_⟩
  · intro U
    by_cases hU : 2 ≤ U.card
    · apply ht U
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩
    by_cases hz : U = ∅
    · subst U
      exact hscalar
    have hcard : U.card = 1 := by
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
      omega
    have hzero (i : HmsosSampledUVTorusTuple T E) : torus i U = 0 := by
      unfold torus
      by_contra hne
      have hb := hmsosSampledUVProjectedTorusTuple_chargeBalanced F β ξ hT cut.cutoff.weights
        cut S.family S.member y out _ _ i U (right_ne_zero_of_mul hne)
      have h := Finset.card_filter_add_card_filter_not (s := U) (fun j => (out j).2 = true)
      have heq : U.filter (fun j => ¬ (out j).2 = true) =
          U.filter (fun j => (out j).2 = false) := by
        ext j
        simp only [Finset.mem_filter]
        cases (out j).2 <;> simp
      rw [heq, hcard] at h
      omega
    simp_rw [hzero, norm_zero]
    exact summable_zero
  · have hB : 0 ≤ rate c * B := by
      unfold rate B
      positivity
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    change ENNReal.ofReal (∑ U ∈ outputs, weight U *
      ‖(∑' i, torus i U) - (monomialBasis n).coord U V‖) ≤ _
    simp_rw [fun U => (hp U).2]
    exact hm

end TiltedIsing.Impl.Transfer

end
