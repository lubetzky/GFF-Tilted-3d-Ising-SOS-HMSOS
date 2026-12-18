-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSeed

import Mathlib.Tactic

/-! # The fixed-trim seed on the canonical branching address family -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The actual canonical branching addresses refined by their sine
components, Wick histories, complete jet labels, and marked slots. -/
abbrev FreshBranchMarkIndex (I : Type) :=
  (z : (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → Unit ⊕ Unit ⊕ Unit ⊕ I)) ×
    (_u : (i : Fin (z.1 + 2)) → sineAddressComponents (z.2.2 i)) × WickMarkedRootIndex z.2.1.family

/-- For a positive-shell covariance mark, the actual branching family
has a raw mass, a dimensionless readout, and a fixed-trim seed. The
initial-tagged restriction retains its ordinary endpoint activity. -/
theorem KernelChart.sineFreshBranch_seed_of_splitBudget
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {dg : JetKernelOneStepPairingData D.p} {s c₁ cΓ radius b η : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
            (_hS : S.HasDisplacementBound radius) (_hT : T.HasDisplacementBound radius)
            (_hr : 0 < radius) (_hη : 0 < η)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 1 ≤ b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
        let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
            (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
          ‖sineWickCovariance G a b (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        let f (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => radius) * s ^ l.2.order
        (∀ l m a b, Summable (F (D.oldUnitPair H).value l m a b) ∧
          (∑' x, F (D.oldUnitPair H).value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
        (∀ l m a b, Summable (F dg.value l m a b) ∧
          (∑' x, F dg.value l m a b x) ≤ ((η * c₁) / s) * f l a * f m b) →
        let ζ := 1 + KernelChart.z H
        let lam := 2 * (c₁ / cΓ)
        let τ := Real.sqrt ((5 / 4) * cΓ) / b
        ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * τ ≤ 1 →
        let Q := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
          ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
        let I := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
        let _B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → I)
        let F (a : I) := ∑ u : sineAddressComponents a, D.sineInputActivity H R a u κ b s radius
        ∀ x m : ℝ, 0 ≤ x → 0 ≤ m → lam * x ≤ 1 →
          (∑' i, F i) ≤ ENNReal.ofReal x →
          (∑' i : {i : I // Q.initialR i = true}, F i.val) ≤ ENNReal.ofReal m →
        let K (i : FreshBranchMarkIndex R.Ix) :=
          D.sineFreshBranchRoot H R dg s i.1.2.1 i.1.2.2 i.2.1 i.2.2
        let tag (i : FreshBranchMarkIndex R.Ix) :=
          (Q.contract (D.oldUnitPair H)).initialR (.inr (.inr i.1)) = true
        let t := infraredScale D.shell (j + 2)
        (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal (500 * η * lam * x ^ 2) ∧
        (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖) ≤
          ENNReal.ofReal (C * η * lam * x ^ 2) ∧
        (∑' i, wickJoinedNormAt (D.rem (j + 2) (K i)) κ b t) ≤
          ENNReal.ofReal (C * η * lam * x ^ 2) ∧
        (∑' i : {i // tag i}, wickJoinedNormAt (D.rem (j + 2) (K i.val)) κ b t) ≤
          ENNReal.ofReal (C * η * lam * x * m) := by
  let sampler : JetSamplingKernel := D.sampler
  obtain ⟨cap, hcap, htrim⟩ := D.markedFamilies_readout_and_sineRem_of_pretrim hD
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ hκcap
  refine ⟨C * 500, by positivity, ?_⟩
  intro j H R hvalid dg s c₁ cΓ radius b η S T hS hT hr hη hs hb hR G f hg hdg
    ζ lam τ hζ hreserve Q I B F x m hx hm hsmall hF htag K tag t
  obtain ⟨hPre, hPreTag⟩ := D.sineFreshBranchPretrimMass_sum_of_splitBudget hκ.le H R
    S T hS hT hr hη hs (zero_lt_one.trans_le hb) hR hg hdg hζ hreserve x m hx hm hsmall hF htag
  let P (i : FreshBranchMarkIndex R.Ix) := (wickJoinedReweight (K i) κ s).pretrimNorm κ b s
  have hFull : (∑' i, P i) ≤ ENNReal.ofReal (500 * η * lam * x ^ 2) := by
    change (∑' i : (z : B) × ((u : (i : Fin (z.1 + 2)) →
      sineAddressComponents (z.2.2 i)) × WickMarkedRootIndex z.2.1.family), P i) ≤ _
    rw [ENNReal.tsum_sigma']
    refine (le_of_eq ?_).trans hPre
    apply tsum_congr
    intro z
    rw [ENNReal.tsum_sigma', tsum_fintype]
    simp only [tsum_fintype, P, K]
  let e : ((z : {z : B // (Q.contract (D.oldUnitPair H)).initialR (.inr (.inr z)) = true}) ×
      (u : (i : Fin (z.val.1 + 2)) → sineAddressComponents (z.val.2.2 i)) ×
        WickMarkedRootIndex z.val.2.1.family) ≃ {i : FreshBranchMarkIndex R.Ix // tag i} :=
    { toFun := fun z => ⟨⟨z.1.val, z.2⟩, z.1.property⟩
      invFun := fun i => ⟨⟨i.val.1, i.property⟩, i.val.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hTagged : (∑' i : {i // tag i}, P i.val) ≤ ENNReal.ofReal (500 * η * lam * x * m) := by
    rw [← e.tsum_eq]
    rw [ENNReal.tsum_sigma']
    refine (le_of_eq ?_).trans hPreTag
    apply tsum_congr
    intro z
    rw [ENNReal.tsum_sigma', tsum_fintype]
    simp only [tsum_fintype, e, Equiv.coe_fn_mk, P, K]
  have hFull' := htrim b hb (j + 1) hvalid K _ (by simpa only [← hs] using hFull)
  have hTag' := htrim b hb (j + 1) hvalid (fun i : {i // tag i} => K i.val) _
    (by simpa only [← hs] using hTagged)
  exact ⟨hFull'.1, hFull'.2.1.trans_eq (congrArg ENNReal.ofReal (by ring)),
    hFull'.2.2.trans_eq (congrArg ENNReal.ofReal (by ring)),
    hTag'.2.2.trans_eq (congrArg ENNReal.ofReal (by ring))⟩

end TiltedIsing.Impl.RG.Packet3
