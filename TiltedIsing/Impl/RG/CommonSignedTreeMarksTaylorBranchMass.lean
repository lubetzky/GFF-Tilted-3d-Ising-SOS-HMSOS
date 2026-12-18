-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCovarianceSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorBranchPretrim

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTags
import Mathlib.Tactic

/-! # Ordinary branching addresses for the fixed Taylor remainder -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- The branching sums use the actual ordered child tuples, both on the
full output and on the restriction meeting the initial remainder. -/
theorem KernelChart.taylorPreparedBranch_joinedMass_of_joined
    (D : KernelChart) (hD : D.loc = .taylor) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist j) (Q : KernelRoots D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
        ∀ {c₁ cΓ b : ℝ}, 1 ≤ b →
        let s := infraredScale D.shell j
        let g := D.oldUnitPair H
        JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
        let ζ := 1 + KernelChart.z H
        ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        ∀ x m : ℝ, 0 ≤ x → 0 ≤ m → (c₁ / cΓ) * x ≤ 1 →
          (∑' a, wickJoinedNormAt (Q.term a) κ b s) ≤ ENNReal.ofReal x →
          (∑' a : {a : Q.Ix // Q.initialR a = true}, wickJoinedNormAt (Q.term a.val) κ b s) ≤
            ENNReal.ofReal m →
          let O := (Q.map (JetKernel.normalize ζ)).contract (D.pair H)
          let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → Q.Ix)
          let K (a : B) := D.rem (j + 1) (O.term (.inr (.inr a)))
          let t := infraredScale D.shell (j + 1)
          (∑' a, wickJoinedNormAt (K a) κ b t) ≤ ENNReal.ofReal (C * (c₁ / cΓ) * x ^ 2) ∧
          (∑' a : {a : B // O.initialR (.inr (.inr a)) = true},
            wickJoinedNormAt (K a.val) κ b t) ≤ ENNReal.ofReal (C * (c₁ / cΓ) * x * m) := by
  obtain ⟨cap, hcap, htrim⟩ := D.markedFamilies_readout_and_taylorRem_of_pretrim hD
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ hκcap
  refine ⟨C * 2, by positivity, ?_⟩
  intro j H Q hvalid c₁ cΓ b hb s g S ζ hζ hreserve x m hx hm hsmall hQ htag O B K t
  let A (a : Q.Ix) := wickJoinedNormAt (Q.term a) κ b s
  let V (a : B) := O.term (.inr (.inr a))
  let P (a : B) := (wickJoinedReweight (V a) κ s).pretrimNorm κ b s
  have hterm (a : B) : V a = ((Q.contract g).term (.inr (.inr a))).normalize ζ := by
    have he := Q.contract_fieldUnits g ζ hζ (.inr (.inr a))
    rw [D.rescale_oldUnitPair H hζ] at he
    exact he
  have htuple (r : ℕ) (a : Fin (r + 2) → Q.Ix) :
      (∑' d, P ⟨r, d, a⟩) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          (c₁ / cΓ) ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) * ∏ i, A (a i) := by
    have hpoint (d : JetKernelOneStepColorDatum (r + 2)) : V ⟨r, d, a⟩ =
        (((JetKernel.oneStepColorContraction g (r + 2) d (fun i => Q.term (a i))).smul
          ((r + 2).factorial : ℂ)⁻¹)).normalize ζ := hterm ⟨r, d, a⟩
    have hfinite i : A (a i) < ⊤ := (ENNReal.le_tsum (a i)).trans_lt (hQ.trans_lt ENNReal.ofReal_lt_top)
    have hs := wickJoined_canonical_branching_pretrim_estimate_of_finite S
      (zero_lt_one.trans_le hb) hκ.le ζ (r := r + 1) (by omega) hζ hreserve
      (fun i => Q.term (a i)) hfinite
    dsimp only [P]
    simp_rw [hpoint]
    simpa only [show r + 1 + 1 = r + 2 from rfl,
      show r + 2 - 1 = r + 1 by omega, one_div, inv_pow] using hs
  have htag' : (∑' a : {a : (Q.map (JetKernel.normalize ζ)).Ix //
      (Q.map (JetKernel.normalize ζ)).initialR a = true}, A a.val) ≤ ENNReal.ofReal m := htag
  obtain ⟨hp, hpt⟩ := (Q.map (JetKernel.normalize ζ)).branchSeries_le_of_tuple_mass (D.pair H)
    A (c₁ / cΓ) x m (div_nonneg S.line_pos.le S.gram_pos.le) hx hm hsmall hQ htag' P htuple
  obtain ⟨_, _, h⟩ := htrim b hb j hvalid V _ hp
  obtain ⟨_, _, ht⟩ := htrim b hb j hvalid
    (fun a : {a : B // O.initialR (.inr (.inr a)) = true} => V a.val) _ hpt
  exact ⟨h.trans_eq (congrArg ENNReal.ofReal (by ring)), ht.trans_eq (congrArg ENNReal.ofReal (by ring))⟩

end TiltedIsing.Impl.RG.Packet3
