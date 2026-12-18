-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainPairingPretrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePairingMass

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import Mathlib.Tactic

/-! # Restricted branching sums at a moving primitive pairing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- A tagged Taylor branching row uses one tagged child budget and the
ordinary budget for its siblings, at an arbitrary old-unit pairing. -/
theorem KernelRoots.branch_joinedPretrimTaggedMass_of_joined {p} (U : KernelRoots p)
    {g : JetKernelOneStepPairingData p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hU : (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal x)
    (m : ℝ) (hm : 0 ≤ m)
    (hTag : (∑' i : {i : U.Ix // U.initialR i = true}, wickJoinedNormAt (U.term i.val) κ b s)
      ≤ ENNReal.ofReal m) :
    let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → U.Ix)
    (∑' a : {a : B // (U.contract g).initialR (.inr (.inr a)) = true}, (wickJoinedReweight (((JetKernel.oneStepColorContraction g (a.val.1 + 2) a.val.2.1
      (fun i => U.term (a.val.2.2 i))).smul ((a.val.1 + 2).factorial : ℂ)⁻¹).normalize ζ)
      κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x * m) := by
  intro B
  let A (i : U.Ix) := wickJoinedNormAt (U.term i) κ b s
  let F (a : B) := (wickJoinedReweight (((JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1
    (fun i => U.term (a.2.2 i))).smul ((a.1 + 2).factorial : ℂ)⁻¹).normalize ζ)
    κ s).pretrimNorm κ b s
  apply (U.branchSeries_le_of_tuple_mass g A (c₁ / cΓ) x m
    (div_nonneg S.line_pos.le S.gram_pos.le) hx hm hsmall hU hTag F ?_).2
  intro r a
  have hf i : A (a i) < ⊤ := (ENNReal.le_tsum (a i)).trans_lt (hU.trans_lt ENNReal.ofReal_lt_top)
  dsimp only [F]
  have h := wickJoined_canonical_branching_pretrim_estimate_of_finite S hb hκ ζ
    (r := r + 1) (by omega) hζ hreserve (fun i => U.term (a i)) hf
  simpa only [show r + 1 + 1 = r + 2 from rfl, show r + 2 - 1 = r + 1 by omega,
    one_div, inv_pow] using h

/-- A tagged sine branching row uses one tagged child budget. The complete
label includes the signed displacement sum before the absolute value. -/
theorem KernelChart.sinePreparedBranch_pretrimTaggedMass_of_pairing (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
      (g : JetKernelOneStepPairingData D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 1 ≤ b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        let ζ := 1 + KernelChart.z H
        ζ ≠ 0 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        let I := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
        let U := D.rootInput H (R.insert (D.oldLocal H))
        let O := U.contract (rescalePairing g ζ)
        let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix)
        let F (a : I) := ∑ u : sineAddressComponents a, D.sineInputActivity H R a u κ b s radius
        ∀ x m : ℝ, 0 ≤ x → 0 ≤ m → (c₁ / cΓ) * x ≤ 1 →
          (∑' i, F i) ≤ ENNReal.ofReal x →
          (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s) ≤
            ENNReal.ofReal m →
        let W (a : B) := (wickJoinedReweight (O.term (.inr (.inr a))) κ s).pretrimNorm κ b s
        (∑' a : {a : B // O.initialR (.inr (.inr a)) = true}, W a.val) ≤
          ENNReal.ofReal (2 * (c₁ / cΓ) * x * m) := by
  letI sampler : JetSamplingKernel := D.sampler
  obtain ⟨cap, hcap, htuple⟩ := KernelChart.sinePreparedBranch_tuple_pretrimMass_le_of_pairing
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  intro j H R g hvalid s c₁ cΓ radius b S hS hr hs hb hR hline ζ hζ hreserve I U O B F x m hx hm hsmall hF hR₀ W
  have hb' : 0 < b := zero_lt_one.trans_le hb
  let Q := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
    ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
  obtain ⟨hQ, htag⟩ := D.sineInputActivity_initial_sum_eq_of_joined H R κ b s radius hb'
    S.scale_pos hR
  have hU : U = Q.map (JetKernel.normalize ζ) :=
    (D.rootInput_eq_oldUnitMap H (R.insert (D.oldLocal H)) hζ).trans
      (congrArg (fun q => q.map (JetKernel.normalize ζ)) hQ)
  have ht : ∀ (r : ℕ) (a : Fin (r + 2) → Q.Ix),
      (∑' d, (wickJoinedReweight
        (((JetKernel.oneStepColorContraction (rescalePairing g ζ) (r + 2) d
          (fun i => (Q.term (a i)).normalize ζ)).smul ((r + 2).factorial : ℂ)⁻¹)) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          (c₁ / cΓ) ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) * ∏ i, F (a i) := by
    intro r a
    have hfin i : F (a i) < ⊤ := (ENNReal.le_tsum (a i)).trans_lt (hF.trans_lt ENNReal.ofReal_lt_top)
    have h := htuple κ hκ hκcap D hD H R g hvalid S hS hr hs hb' hR hline
      hζ hreserve a hfin
    change (∑' d, (wickJoinedReweight
        (((JetKernel.oneStepColorContraction (rescalePairing g ζ) (r + 2) d
          (fun i => (Q.term (a i)).normalize ζ)).smul ((r + 2).factorial : ℂ)⁻¹)) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) * ∏ i, F (a i) at h
    simpa only [one_div, inv_pow] using h
  have hQtag : (∑' i : {i : Q.Ix // Q.initialR i = true}, F i.val) ≤ ENNReal.ofReal m :=
    htag.le.trans hR₀
  have hboth := (Q.map (JetKernel.normalize ζ)).branchSeries_le_of_tuple_mass (rescalePairing g ζ)
    F (c₁ / cΓ) x m (div_nonneg S.line_pos.le S.gram_pos.le) hx hm hsmall hF hQtag
    (fun z => (wickJoinedReweight
      (((Q.map (JetKernel.normalize ζ)).contract (rescalePairing g ζ)).term (.inr (.inr z))) κ s).pretrimNorm κ b s)
    ht
  dsimp only [W, B, O]
  rw [hU]
  exact hboth.2

end TiltedIsing.Impl.RG.Packet3
