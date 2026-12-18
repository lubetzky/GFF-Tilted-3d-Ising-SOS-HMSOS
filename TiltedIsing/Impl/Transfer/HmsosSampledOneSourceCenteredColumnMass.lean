-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRepresentativeMass
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfReadout
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRemainderInitialization
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredColumns
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceReconstruction
import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Tactic

/-! # Joint anchored mass of the centered marked expansion -/

public section

namespace TiltedIsing.Impl.RG

/-- At one shell, the entire centered marked expansion is absolutely
summable in its incoming degree, labels, sites, and column index.
The subtraction adds terms only at the finitely many zero-jet
bilinear contacts. This fixed-scale mass is used for signed exchanges
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceCenteredColumns_discMass_of_weightedCoordinates
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2) :
    let w (z : SourceRGRawSourceIndex) := hmsosSampledSourceDiscWeight κ ρ s 0 ⟨2 * z.1 + 2, z.2⟩
    let C (z i : SourceRGRawSourceIndex) :=
      v i * sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i)
        (2 * z.1 + 2) z.2.1 z.2.2
    Summable (fun z : SourceRGRawSourceIndex × SourceRGRawSourceIndex => w z.1 * ‖C z.1 z.2‖) := by
  classical
  intro w C
  let A (z : SourceRGRawSourceIndex) := w z * ∑' i, ‖C z i‖
  let contact (z : SourceRGRawSourceIndex) := 2 * z.1 + 2 = 2 ∧ jetWordOrder z.2.1 = 0 ∧ z.2.2 = 0
  have hw z : 0 ≤ w z := by
    unfold w hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hA z : 0 ≤ A z := mul_nonneg (hw z) (tsum_nonneg (fun _ => norm_nonneg _))
  have hex (z : SourceRGRawSourceIndex) (hz : ¬ contact z) :
      A z = w z * ‖U (2 * z.1 + 2) z.2.1 z.2.2‖ := by
    obtain ⟨k, α, x⟩ := z
    have hsub : ¬ (2 * k + 2 = 2 ∧ jetWordOrder α = 0 ∧ x = 0) := hz
    let z : SourceRGRawSourceIndex := ⟨k, α, x⟩
    have hzero (i : SourceRGRawSourceIndex) (hi : i ≠ z) : C z i = 0 := by
      simp only [C, z, sourceRGRawMarginalRemainder, ite_eq_right hsub, sub_zero,
        sourceRGRawWeightedCoordinateKernel_apply_even, ite_eq_right hi, mul_zero]
    have h := (sourceRGRawMarginalRemainder_eq_centeredColumns_of_weightedCoordinates
      hκ hρ hs U v hv k α x).2
    change sourceRGRawMarginalRemainder U (2 * k + 2) α x = ∑' i, C z i at h
    rw [tsum_eq_single z hzero, sourceRGRawMarginalRemainder, ite_eq_right hsub, sub_zero] at h
    change w z * (∑' i, ‖C z i‖) = w z * ‖U (2 * k + 2) α x‖
    rw [tsum_eq_single z (fun i hi => by rw [hzero i hi, norm_zero]), ← h]
  have hU := hmsosSampledSourceRepresentative_discMass_of_weightedCoordinates hρ hs U v hv
  have hoff : Summable (fun z => if contact z then 0 else A z) := by
    refine hU.of_nonneg_of_le (fun z => by split; exacts [le_rfl, hA z]) ?_
    intro z
    by_cases hz : contact z
    · rw [ite_eq_left hz]
      exact mul_nonneg (hw z) (norm_nonneg _)
    · rw [ite_eq_right hz, hex z hz]
  let contacts : Finset SourceRGRawSourceIndex :=
    Finset.univ.image (fun α : Fin 2 → JetLeg => ⟨0, α, 0⟩)
  have hon : Summable (fun z => if contact z then A z else 0) := by
    apply summable_of_ne_finset_zero (s := contacts)
    rintro ⟨k, α, x⟩ hmem
    apply ite_eq_right
    rintro ⟨hk, -, hx⟩
    change 2 * k + 2 = 2 at hk
    change x = 0 at hx
    have hk' : k = 0 := by omega
    subst k
    subst x
    exact hmem (Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩)
  have hsA : Summable A :=
    (hoff.add hon).congr (fun z => by by_cases hz : contact z <;> simp [hz])
  refine (summable_prod_of_nonneg (fun z => mul_nonneg (hw z.1) (norm_nonneg _))).mpr ⟨?_, ?_⟩
  · intro z
    exact ((sourceRGRawMarginalRemainder_eq_centeredColumns_of_weightedCoordinates
      hκ hρ hs U v hv z.1 z.2.1 z.2.2).1).mul_left (w z)
  · exact hsA.congr (fun z => (tsum_mul_left.symm : _ = _))

/-- The centered marked expansion has finite full disc mass. The
odd and scalar coefficient fibers vanish in every weighted column
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceCenteredColumns_fullDiscMass_of_weightedCoordinates
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2) :
    let L (i : SourceRGRawSourceIndex) : SourceRGRawKernel := fun n α x =>
      v i * sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i) n α x
    Summable (fun z : SourceRGRawSourceIndex × HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z.2 * ‖L z.1 z.2.1 z.2.2.1 z.2.2.2‖) := by
  classical
  intro L
  let embed (z : SourceRGRawSourceIndex × SourceRGRawSourceIndex) :
      SourceRGRawSourceIndex × HmsosSampledSourceCoefficient := (z.2, ⟨2 * z.1.1 + 2, z.1.2⟩)
  have he : Function.Injective embed := by
    rintro ⟨⟨k, α, x⟩, i⟩ ⟨⟨m, β, y⟩, i'⟩ h
    have hi : i = i' := congrArg Prod.fst h
    have hkm : 2 * k + 2 = 2 * m + 2 := congrArg (fun z => z.2.1) h
    have hk : k = m := by omega
    subst m
    subst i'
    have hxy : (α, x) = (β, y) := (Sigma.mk.inj (congrArg Prod.snd h)).2.eq
    cases hxy
    rfl
  let F (z : SourceRGRawSourceIndex × HmsosSampledSourceCoefficient) :=
    hmsosSampledSourceDiscWeight κ ρ s 0 z.2 * ‖L z.1 z.2.1 z.2.2.1 z.2.2.2‖
  have h := (hmsosSampledSourceCenteredColumns_discMass_of_weightedCoordinates hκ hρ hs U v hv).hasSum
  change HasSum (F ∘ embed) _ at h
  rw [← hasSum_extend_zero he] at h
  refine h.summable.congr (fun z => ?_)
  by_cases hz : z ∈ Set.range embed
  · obtain ⟨w, rfl⟩ := hz
    exact he.extend_apply _ _ w
  · rw [Function.extend_apply' _ _ _ hz]
    obtain ⟨i, n, α, x⟩ := z
    have hn (k : ℕ) : n ≠ 2 * k + 2 := by
      intro hk
      subst n
      exact hz ⟨(⟨k, α, x⟩, i), rfl⟩
    have hc : ¬ (n = 2 ∧ jetWordOrder α = 0 ∧ x = 0) := fun h => hn 0 h.1
    change 0 = F (i, ⟨n, α, x⟩)
    simp only [F, L, sourceRGRawMarginalRemainder, sourceRGRawWeightedCoordinateKernel,
      sourceRGRawSector, dite_eq_right (hn i.1), ite_eq_right hc, sub_zero, mul_zero, norm_zero]

end TiltedIsing.Impl.RG
