-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedOutputReassembly
import TiltedIsing.Impl.RG.JetKernelSeries
import Mathlib.Tactic

/-! # The normalization and receiving step on the actual folded family -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The successor transports the normalized inherited sum and the signed
trim of the same fast raw addresses. The contracted raw output and its
all-slow input can be compared first, then the fast comparison follows
by `FoldedTaylorChildTransport.of_add_left` (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioFolded_inherit_succ_childTransport_of_masses
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ b : ℝ}, 0 < κ → κ ≤ cap → 1 ≤ b →
      ∀ {κ' b' : ℝ}, 0 < κ' → 0 < b' →
      ∀ (w z : ℕ → ℝ) (line cut j : ℕ), j + 2 < cut →
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        let S := printedFixedRatioFoldedProjectionCut E 0 w z false 1 line cut
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let l := j + 1
        let s := infraredScale E l
        let t := infraredScale E (j + 2)
        let t' := infraredScale D.shell (j + 2)
        let R := S.inherit ζ j
        let V := S.input ζ j
        let O := V.contract (S.pair l)
        let N := S.inherit ζ (j + 1)
        let K (i : PrintedFastIx V.Ix) := (O.term (.inr i)).normalize (ζ (j + 2))
        (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) < ⊤ →
        (∑' i, (N.term i).normAt κ b t) < ⊤ →
        ∀ (I F : JetKernel D.shell.p),
          (I.normalize (ζ (j + 2))).FiniteAt κ' b' t' → F.FiniteAt κ' b' t' →
          (F.trim D.shell (j + 2)).FiniteAt κ' b' t' →
          FoldedTaylorChildTransport D E l (JetKernel.tsum R.term) I →
          FoldedTaylorChildTransport D E (j + 2) (JetKernel.tsum K) F →
          FoldedTaylorChildTransport D E (j + 2) (JetKernel.tsum N.term)
            ((I.normalize (ζ (j + 2))).add (F.trim D.shell (j + 2))) := by
  obtain ⟨cap, hcap, H⟩ := printedFixedRatioFolded_prepare_tsum_childTransport_of_masses D E
  refine ⟨cap, hcap, ?_⟩
  intro κ b hκ hc hb κ' b' hκ' hb' w z line cut j hcut sampling
  let _ : JetSamplingKernel := sampling
  intro S ζ l s t t' R V O N K hK hN I F hI hF hT hCarry hFast
  let C (i : R.Ix) := (R.term i).normalize (ζ (j + 2))
  let P := S.prepare (j + 2)
  have ht : 0 < t := div_pos E.dStar.property (by positivity)
  have ht' : 0 < t' := div_pos D.shell.dStar.property (by positivity)
  have hb'₀ : 0 < b := zero_lt_one.trans_le hb
  have hparts : (∑' i, (C i).normAt κ b t) + (∑' i, (P (K i)).normAt κ b t) < ⊤ := by
    change (∑' i : R.Ix ⊕ PrintedFastIx V.Ix,
      (Sum.elim C (P ∘ K) i).normAt κ b t) < ⊤ at hN
    rw [ENNReal.summable.tsum_sum ENNReal.summable] at hN
    exact hN
  obtain ⟨hCN, hPN⟩ := ENNReal.add_lt_top.mp hparts
  have hCF : ((JetKernel.tsum R.term).normalize (ζ (j + 2))).FiniteAt κ b t := by
    rw [JetKernel.normalize_tsum]
    exact (JetKernel.tsum_normAt_le C κ b t).trans_lt hCN
  have hPF : (JetKernel.tsum (P ∘ K)).FiniteAt κ b t :=
    (JetKernel.tsum_normAt_le (P ∘ K) κ b t).trans_lt hPN
  have hC := (hCarry.normalize (ζ (j + 2))).succ (show 1 ≤ l by omega)
  have hP := H hκ hc hb hκ' hb' l (by omega) K F hK hF hT hFast 0 w z 1 line cut hcut hPN
  rw [printedFixedRatioFoldedInherit_tsum_eq_of_mass S ζ j hb'₀ ht hN]
  exact hC.add hP hκ.le hb'₀ ht hκ'.le hb' ht' hCF hPF hI hT

end TiltedIsing.Impl.Reference.GMT17Printed
