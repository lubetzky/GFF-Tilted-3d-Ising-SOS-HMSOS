-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSelf
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineAddressExpansion

import Mathlib.Tactic

/-! # The initial-tagged unary roots in the actual sine recursion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem taggedSelf_mass_insert_locals {p} (R : KernelRoots p)
    (L K Q : JetKernel p) (g : JetKernelOneStepPairingData p) (ζ : ℂ) (hζ : ζ ≠ 0)
    (f : JetKernel p → ENNReal) :
    let E := ((R.insert L).insert K).insert Q
    let U := E.map (JetKernel.normalize ζ)
    let O := U.contract (rescalePairing g ζ)
    let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
    let P := R.contract g
    (∑' a : {a : A // O.initialR (.inr (.inl a)) = true}, f (O.term (.inr (.inl a.val)))) =
      ∑' a : {a : JetKernelOneStepCanonicalSelfIndex × R.Ix //
        P.initialR (.inr (.inl a)) = true}, f ((P.term (.inr (.inl a.val))).normalize ζ) := by
  intro E U O A P
  let e : {a : JetKernelOneStepCanonicalSelfIndex × R.Ix //
      P.initialR (.inr (.inl a)) = true} ≃
      {a : A // O.initialR (.inr (.inl a)) = true} :=
    { toFun a := ⟨(a.val.1, .inr (.inr (.inr a.val.2))), a.property⟩
      invFun a := by
        rcases a with ⟨⟨z, i | i | i | i⟩, hi⟩
        · exact Bool.noConfusion hi
        · exact Bool.noConfusion hi
        · exact Bool.noConfusion hi
        · exact ⟨(z, i), hi⟩
      left_inv _ := rfl
      right_inv a := by
        rcases a with ⟨⟨z, i | i | i | i⟩, hi⟩
        · exact Bool.noConfusion hi
        · exact Bool.noConfusion hi
        · exact Bool.noConfusion hi
        · rfl }
  rw [← e.tsum_eq]
  apply tsum_congr
  intro a
  congr 1
  let i : (E.contract g).Ix := .inr (.inl (a.val.1, .inr (.inr (.inr a.val.2))))
  exact E.contract_fieldUnits g ζ hζ i

/-- The tagged self-contractions in the actual prepared family contain
only propagated remainder children. Their fixed sine trim costs the
unary reserve and the original joined mass of the tagged children. -/
theorem KernelChart.sineRootInput_taggedSelf_joinedMass_of_finiteAt
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ (H : Hist (j + 1)) (R : KernelRoots D.p) (c₁ cΓ : ℝ),
          let s := infraredScale D.shell (j + 1)
          let t := infraredScale D.shell (j + 2)
          JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
          let ζ := 1 + KernelChart.z H
          ‖ζ - 1‖ ≤ (1 / 96 : ℝ) →
          1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
          (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
          let U := D.rootInput H (R.insert (D.oldLocal H))
          let O := U.contract (D.pair H)
          let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
          (∑' a : {a : A // O.initialR (.inr (.inl a)) = true},
            wickJoinedNormAt (D.rem (j + 2) (O.term (.inr (.inl a.val)))) κ b t) ≤
            ENNReal.ofReal (C * (Real.sqrt cΓ / b) ^ 2) *
              ∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s := by
  obtain ⟨cap, hcap, hself⟩ := D.sineContract_self_joinedMass_of_finiteAt hD
  refine ⟨cap, hcap, fun κ hκ hcapκ => ?_⟩
  obtain ⟨C, hC, hself⟩ := hself κ hκ hcapκ
  refine ⟨C, hC, ?_⟩
  intro b hb j hvalid H R c₁ cΓ s t P ζ hζ hreserve hR U O A
  have hne : ζ ≠ 0 := by
    intro hz
    rw [hz] at hζ
    norm_num at hζ
  let Q := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
    ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
  have hU : U = Q.map (JetKernel.normalize ζ) := by
    change D.rootInput H (R.insert (D.oldLocal H)) = _
    rw [D.rootInput_eq_oldUnitMap H _ hne, show D.oldUnitRootInput H (R.insert (D.oldLocal H)) = Q from
      (D.oldUnitSineInput_value_eq_sum hD H R 0 (fun i => i.elim0) (fun i => i.elim0)).1]
  have hpair := D.rescale_oldUnitPair H hne
  have hmass := taggedSelf_mass_insert_locals R (D.oldLocal H)
    ((D.kin (j + 1) (KernelChart.z H)).smul (-1))
    ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
    (D.oldUnitPair H) ζ hne (fun F => wickJoinedNormAt (D.rem (j + 2) F) κ b t)
  have hbound := (hself b hb (j + 1) hvalid R (D.oldUnitPair H) c₁ cΓ P ζ hζ hreserve hR).2
  dsimp only at hmass hbound
  rw [hpair, ← hU] at hmass
  exact hmass.le.trans hbound

end TiltedIsing.Impl.RG.Packet3
