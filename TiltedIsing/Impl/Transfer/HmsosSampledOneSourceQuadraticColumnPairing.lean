-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingColumnPairing
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRemainderOperator
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
import Mathlib.Tactic

/-! # Exact tests and coordinates of the selected quadratic column -/

public section

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Match the quadratic column selected by the operator construction
with one outgoing kernel. Its weighted coordinates are exactly the
column coefficients, and its successor low-field tests agree with the
raw branch with the centered marked subtraction in its marked slot
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceQuadraticColumn_pairing_of_countedMass
    (D : AdaptedInfraredCutoffData) (j : ℕ) (g : JetKernelOneStepPairingData D.shell.p) (ζ : ℂ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hcut : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi)
    (V U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hUdeg : ∀ n, n ≠ 2 → ∀ α x, U n α x = 0)
    (hUcharge : ∀ n α x, (∑ l, jetKernelOneStepColorCharge (α l)) ≠ 0 → U n α x = 0)
    (hcol : HmsosSampledSourceQuadraticBranchColumn D j g ζ κ ρ V U v) :
    let s := infraredScale D.shell j
    let X := sourceRGRawMarginalRemainder U
    let B := sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V X)
    Summable (fun z => ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V X z‖) →
    ∃ W : SourceRGRawKernel,
      HmsosSampledSourceCenteredPairingAt D (j + 1) B W ∧
      ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i : ℂ) *
        W (2 * i.1 + 2) i.2.1 i.2.2 := by
  classical
  intro s X B hmass
  let A := SourceRGRawActiveOutgoingDatum
  let I := HmsosSampledSourceBranchIndex
  let valid (z : I) := z.2.2 z.2.1 = 2 ∧ ∀ l, 2 ≤ z.2.2 l ∧ Even (z.2.2 l)
  let Q (z : I) := SourceRGBilinearOutgoingSector (r := z.1 + 1) z.2.2
  let J := Σ z : {z : I // valid z}, Q z.val
  let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
  let C := sourceRGRawActiveOutgoingBranchKernel g ζ V X
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hC := hmsosSampledOneSourceActiveOutgoingMass_of_countedMass g ζ κ ρ s hρ.le hs.le V X hmass
  obtain ⟨raw, hdraw, hraw, hv⟩ := hcol
  let F (a : J) := sourceRGRawNormalizedSector ζ (raw a.1 a.2)
  obtain ⟨hF, -, -, -⟩ := sourceRGBilinearOutgoingSum_le_of_representativeMass
    (fun a : J => a.2.datum.external) (fun a => a.2.orderExcess)
    (fun a => a.2.external_eq) (fun a => raw a.1 a.2) ζ hρ.le hs.le
      ((Equiv.sigmaAssoc (fun (z : {z : I // valid z}) (q : Q z.val) => (Fin (2 * q.orderExcess + 2) → JetLeg) ×
        (Fin (2 * q.orderExcess + 2) → ℤ × ℤ))).summable_iff.mpr hraw)
  let forget (a : J) : SourceRGRawValidOutgoingDatum := ⟨⟨a.1.val, a.1.property.2⟩, a.2⟩
  let e (a : J) : A := sourceRGRawValidOutgoingDatum_canonical (forget a)
  have he : Function.Injective e := by
    intro a b h
    have hab : forget a = forget b := sourceRGRawActiveOutgoingDatum_equiv.symm.injective h
    have hz : a.1 = b.1 := Subtype.ext
      (congrArg (fun t : SourceRGRawValidOutgoingDatum => t.1.val) hab)
    cases a with
    | mk z q =>
      cases b with
      | mk z' q' =>
        dsimp only at hz
        subst z'
        have hq : q = q' := (Sigma.mk.inj hab).2.eq
        cases hq
        rfl
  let W : A → SourceRGRawKernel := Function.extend e F (fun _ => 0)
  have hW (a : J) : W (e a) = F a := he.extend_apply _ _ a
  have hx (a : A) (ha : ¬∃ b, e b = a) : W a = 0 := Function.extend_apply' _ _ _ ha
  have houtside (a : A) (ha : ¬∃ b, e b = a) : C a = 0 := by
    have hr : (a.val.2.1.family.words a.val.2.2).length ≠ 2 := by
      intro h
      let b := sourceRGRawActiveOutgoingDatum_counted a
      have h' : b.1.val.2.2 b.1.val.2.1 = 2 := (a.val.2.1.length a.val.2.2).symm.trans h
      let c : J := ⟨⟨b.1.val, h', b.1.property⟩, b.2⟩
      exact ha ⟨c, sourceRGRawActiveOutgoingDatum_leftInverse a⟩
    have hc := sourceRGRawColorContraction_eq_zero_of_slot g a.val.2.1
      (Function.update (fun _ => V) a.val.2.2 X) a.val.2.2 (fun α x => by
        simp only [Function.update_self, X, sourceRGRawMarginalRemainder, hUdeg _ hr,
          hr, false_and, ite_false, sub_zero])
    funext n α x
    simp only [C, sourceRGRawActiveOutgoingBranchKernel, sourceRGRawNormalize, hc,
      Pi.zero_apply, mul_zero]
  let embed (z : SourceRGRawSourceIndex × J) := (z.1, e z.2)
  have hembed : Function.Injective embed := by
    intro a b h
    apply Prod.ext
    · exact congrArg (fun z : SourceRGRawSourceIndex × A => z.1) h
    · exact he (congrArg (fun z : SourceRGRawSourceIndex × A => z.2) h)
  have hM : Summable (fun z : SourceRGRawSourceIndex × A =>
      w z.1 * ‖W z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) := by
    have h := hF.hasSum
    rw [← hasSum_extend_zero hembed] at h
    apply h.summable.congr
    rintro ⟨i, a⟩
    by_cases ha : ∃ b, e b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [← show embed (i, b) = (i, e b) from rfl, hembed.extend_apply _ _ (i, b)]
      exact congrArg (fun L : SourceRGRawKernel => w i * ‖L (2 * i.1 + 2) i.2.1 i.2.2‖) (hW b).symm
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨u, b⟩, h⟩; exact ha ⟨b, congrArg Prod.snd h⟩)]
      simp only [hx a ha, Pi.zero_apply, norm_zero, mul_zero]
  have hPair (a : A) : HmsosSampledSourceCenteredPairingAt D (j + 1) (C a) (W a) := by
    by_cases ha : ∃ b, e b = a
    · obtain ⟨b, rfl⟩ := ha
      have hrow (K : A → SourceRGRawKernel) (hK : Summable (fun z : SourceRGRawSourceIndex × A =>
          w z.1 * ‖K z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖)) :=
        sourceRGRawOutgoingRows_summable_of_weightedMass hκ hρ hs (K (e b))
          (hK.prod_symm.prod_factor (e b))
      have hWrow := hrow W hM
      rw [hW b] at hWrow ⊢
      exact hmsosSampledOneSourceQuadraticDatum_centeredPairing_of_represents
        D j g hcut b.2.datum b.1.val.2.1 _ V U ζ hUcharge (raw b.1 b.2)
        (hdraw b.1 b.2) (hrow C hC) hWrow
    · rw [hx a ha, houtside a ha]
      intro k R φ hR hφ
      simp
  have hv' (i : SourceRGRawSourceIndex) : v i =
      ∑' a, (w i : ℂ) * W a (2 * i.1 + 2) i.2.1 i.2.2 := by
    let f (b : J) := (w i : ℂ) * F b (2 * i.1 + 2) i.2.1 i.2.2
    have hw : 0 ≤ w i := by
      unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
        sourceRGRawSourceWeight jetPositionWeight
      split <;> positivity
    have hf : Summable f := Summable.of_norm ((hF.prod_factor i).congr fun a => by
      simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, F, w, sourceRGRawNormalizedSector])
    have hsum := hf.hasSum
    rw [← hasSum_extend_zero he] at hsum
    have heq (a : A) :
        Function.extend e f 0 a = (w i : ℂ) * W a (2 * i.1 + 2) i.2.1 i.2.2 := by
      by_cases ha : ∃ b, e b = a
      · obtain ⟨b, rfl⟩ := ha
        rw [he.extend_apply _ _ b, hW b]
      · simp only [Function.extend_apply' _ _ _ ha, hx a ha, Pi.zero_apply, mul_zero]
    exact (hv i).trans ((hsum.congr_fun (fun a => (heq a).symm)).tsum_eq.symm)
  exact ⟨fun n α x => ∑' a, W a n α x,
    hmsosSampledOneSourceOutgoingColumnPairing_of_activeRepresentatives
      D j g ζ hκ hρ V X W hPair hC hM v hv'⟩

end TiltedIsing.Impl.RG
