-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaggedPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InheritedTag

import TiltedIsing.Impl.RG.CommonSignedTreeMarksAffineEndpoint
import Mathlib.Tactic

/-! # Uniformly contracting the fixed-trim mass of a distinguished child -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem item4_irrelevant_smul {p} {K : JetKernel p} (h : K.IsIrrelevant) (z : ℂ) :
    (K.smul z).IsIrrelevant := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha x
    simp only [JetKernel.smul, h.1 a ha x, mul_zero]
  · intro a ha x
    simp only [JetKernel.smul, h.2.1 a ha x, mul_zero]
  · intro a ha x
    simp only [JetKernel.smul, h.2.2 a ha x, mul_zero]

/-- Every inherited mark on the actual positive shell contracts by
`jetFlowDecay` in the joined fixed-trim norm. The ordinary incoming
mass and primitive estimates enter through a single activity threshold.
The rescaling of the distinguished family cancels from the result.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_inheritedTrim_step_of_wideMass (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧
      ∀ b c₁ cΓ M A : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A →
      Real.sqrt cΓ / b ≤ 6 / 125 →
      C * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε m : ℝ), 0 < ε → ε ≤ ε₀ → 0 ≤ m →
        ∀ {j : ℕ} {N : Type} (H : Hist (j + 1)) (R : KernelRoots D.p)
          (K : N → JetKernel D.p) (g : JetKernelOneStepPairingData D.p),
          @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
          ‖(H (Fin.last (j + 1))).1‖ ≤ ε → ‖KernelChart.z H‖ ≤ ε →
          let s := infraredScale D.shell (j + 1)
          let t := infraredScale D.shell (j + 2)
          let ζ := 1 + KernelChart.z H
          (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal (A * ε) →
          (match D.loc with
            | .taylor => Nonempty (JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            | .sine => Nonempty (SineBranchShellControl g κ s c₁ cΓ M)) →
          (∀ i, (R.term i).IsIrrelevant) → (∀ i, (K i).IsIrrelevant) →
          (∑' i, wickJoinedNormAt (K i) κ b s) ≤ ENNReal.ofReal m →
          let U := D.rootInput H (R.insert (D.oldLocal H))
          let G := rescalePairing g ζ
          let W (i : SingleMarkStepIx R.Ix N) :=
            U.endpointMarkedContract G (fun k => (K k).normalize ζ) i
          (∑' i, wickJoinedNormAt (D.rem (j + 2) (W i)) κ b t) ≤
            ENNReal.ofReal (jetFlowDecay * m) ∧
          (∑' i, (W i).normAt κ b t) ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
            (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2)) * m) := by
  obtain ⟨cap, hcap, hstep⟩ := D.item4_taggedTrim_decayStep_of_wideMass
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hstep⟩ := hstep κ hκ hk
  refine ⟨C, hC, ?_⟩
  intro b c₁ cΓ M A hb h₁ hΓ hM hA hτ hSelf
  obtain ⟨ε₀, hε₀, hstep⟩ := hstep b c₁ cΓ M (A + 1) hb h₁ hΓ hM (by positivity) hτ hSelf
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε m hε hε₀ hm j N H R K g hv hLoc hz s t ζ hWide hShell hI hK hMass U G W
  let c := ε / (1 + m)
  have hden : 0 < 1 + m := by positivity
  have hc : 0 < c := div_pos hε hden
  have hcm : c * m ≤ ε := by
    calc
      _ ≤ c * (1 + m) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = ε := div_mul_cancel₀ _ hden.ne'
  let L (i : N) := (K i).smul (c : ℂ)
  let R' : KernelRoots D.p := ⟨R.Ix ⊕ N, Sum.elim R.term L, Sum.isRight⟩
  have hL : (∑' i, wickJoinedNormAt (L i) κ b s) ≤ ENNReal.ofReal (c * m) := by
    simp only [L, wickJoinedNormAt_smul, Complex.norm_real, Real.norm_of_nonneg hc.le,
      ENNReal.tsum_mul_left, ENNReal.ofReal_mul hc.le]
    exact mul_le_mul_right hMass _
  have hFull : (∑' i, wickJoinedNormAt (R'.term i) κ b s) ≤ ENNReal.ofReal ((A + 1) * ε) := by
    let F (i : R.Ix ⊕ N) := wickJoinedNormAt (R'.term i) κ b s
    change (∑' i, F i) ≤ _
    rw [ENNReal.summable.tsum_sum ENNReal.summable (f := F)]
    refine (add_le_add hWide (hL.trans (ENNReal.ofReal_le_ofReal hcm))).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hA hε.le) hε.le]
    congr 1
    ring
  let e : N ≃ {i : R'.Ix // R'.initialR i = true} :=
    ⟨fun i => ⟨.inr i, rfl⟩, fun i => match i with
        | ⟨.inl _, hi⟩ => Bool.noConfusion hi
        | ⟨.inr k, _⟩ => k, fun _ => rfl, by
        rintro ⟨i | i, hi⟩
        · exact Bool.noConfusion hi
        · rfl⟩
  have hTag : (∑' i : {i : R'.Ix // R'.initialR i = true},
      wickJoinedNormAt (R'.term i.val) κ b s) ≤ ENNReal.ofReal (c * m) :=
    (e.tsum_eq (fun i : {i : R'.Ix // R'.initialR i = true} =>
      wickJoinedNormAt (R'.term i.val) κ b s)).symm.le.trans hL
  have hIR' (i : R'.Ix) : (R'.term i).IsIrrelevant := by
    rcases i with i | i
    · exact hI i
    · exact item4_irrelevant_smul (hK i) _
  have hNext := hstep ε (c * m) hε.le hε₀ (mul_nonneg hc.le hm) H R' g hv hLoc hz hFull hShell hIR' hTag
  obtain ⟨I', F, tag⟩ := R
  have hIn := D.item4_inheritedTrimMass_le_of_tagged H F K tag G κ b c hc.le
  have hCancel {w : ENNReal} {d : ℝ}
      (h : ENNReal.ofReal c * w ≤ ENNReal.ofReal (d * (c * m))) :
      w ≤ ENNReal.ofReal (d * m) := by
    have hEq : ENNReal.ofReal (d * (c * m)) = ENNReal.ofReal c * ENNReal.ofReal (d * m) := by
      rw [← ENNReal.ofReal_mul hc.le]
      congr 1
      ring
    rw [hEq] at h
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hc)
      ENNReal.ofReal_ne_top).mp (by simpa only [mul_comm] using h)
  exact ⟨hCancel (hIn.1.trans hNext.1), hCancel (hIn.2.trans hNext.2)⟩

end TiltedIsing.Impl.RG.Packet3
