-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidPrefixPaths
import TiltedIsing.Impl.RG.JetKernelTruncation

/-! # Canonical ordinary paths at the outgoing weights -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The ordinary action and fixed-remainder paths at the conclusion weights
are differentiable on one neighbourhood with the canonical indices of the
production recursion. The stronger input weights pay field normalization. -/
theorem KernelChart.item4CanonicalPaths_of_shellControl_of_valid
    (D : KernelChart)
    (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1)) :
    ∃ cap : ℝ, 0 < cap ∧
    ∀ (P : Item4Pencil D) (κ b : ℝ) (hκ : 0 < κ) (_ : κ ≤ cap) (hb : 1 ≤ b) (J : ℕ)
        (Qout : JetKernelTreeNormParameters),
    Qout.s = infraredScale D.shell (J + 1) → Qout.κ ≤ κ → Qout.ρ ≤ b →
    let Q (k : ℕ) : JetKernelTreeNormParameters :=
      ⟨κ, b, infraredScale D.shell k, zero_lt_one.trans_le hb,
        div_pos D.shell.dStar.property (by positivity)⟩
    letI normedInputs (k : ℕ) := instNormedAddCommGroupJetKernelFiniteInputSpace D.p (Q k)
    letI _complexInputs (k : ℕ) := instNormedSpaceComplexJetKernelFiniteInputSpace D.p (Q k)
    let E := Item4EndpointCoordinates D.p (Q 0) J
    let u (x : E) := P.history + (x.pencil P.activity P.relativeActivity P.ratio).history
    ∀ (U : Set E), U.Nonempty → ∀ (R : ℝ), 1 ≤ R → R ≤ Real.sqrt 2 →
    P.V.FiniteAt κ b (infraredScale D.shell 0) → (P.history 0).2 = 0 →
    (∀ k ≤ J, ∃ c₁ cΓ d : ℝ, 0 < d ∧
      Nonempty (JetKernelTreeShellControl (P.basePair k) κ (infraredScale D.shell k) c₁ cΓ) ∧
      Nonempty (JetKernelTreeShellControl (P.covarianceDirection k) κ (infraredScale D.shell k)
        (d * c₁) (d * cΓ))) →
    (∀ k < J, ∀ x ∈ U, let ζ := 1 + (u x (k + 1)).2
      ζ ≠ 0 ∧ ‖ζ⁻¹‖ < R) →
    ∃ F T : Item4RootIx J → Item4EndpointCoordinates D.p (Q 0) J → JetKernelTreeFullSpace D.p Qout,
      (∀ i, DifferentiableOn ℂ (F i) U ∧ DifferentiableOn ℂ (T i) U) ∧
      ∀ x ∈ U, ∀ i, (F i x).val = (P.roots x).term i ∧
        (T i x).val = D.rem (J + 1) ((P.roots x).term i) := by
  obtain ⟨cap, hc, h⟩ := D.item4PrefixPaths_of_shellControl_of_valid hValid
  refine ⟨cap, hc, ?_⟩
  intro P κ b hκ hκcap hb J Qout hs hRate hWeight Q E u U hU R hR hR₂ hV h₀ hShell hDiv
  letI normedInputs (k : ℕ) := instNormedAddCommGroupJetKernelFiniteInputSpace D.p (Q k)
  letI complexInputs (k : ℕ) := instNormedSpaceComplexJetKernelFiniteInputSpace D.p (Q k)
  letI normedDomain : NormedAddCommGroup E :=
    inferInstanceAs (NormedAddCommGroup (Item4EndpointCoordinates D.p (Q 0) J))
  letI complexDomain : NormedSpace ℂ E :=
    inferInstanceAs (NormedSpace ℂ (Item4EndpointCoordinates D.p (Q 0) J))
  obtain ⟨hF, hT⟩ := h P κ b hκ hκcap hb J U R hR hR₂ hV h₀ hShell hDiv J (Nat.le_refl J)
  let Qpre := coefficientRgPretrimParameters (Q J)
  have hsP : Qpre.s = Qout.s := by
    change infraredScale D.shell J / 2 = Qout.s
    rw [hs, infraredScale_succ]
  have hκP : Qout.κ ≤ Qpre.κ := by
    refine hRate.trans ?_
    change κ ≤ Real.sqrt 2 * κ
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)) hκ.le
  obtain ⟨L, hL⟩ := item4_fullChartInclusion_of_weights Qpre Qout hsP hκP hWeight
  obtain ⟨M, hM⟩ := item4_fullChartInclusion_of_weights (Q (J + 1)) Qout hs.symm hRate hWeight
  let M' := M.comp (item4FullChartOfInput (p := D.p) (Q (J + 1)))
  have hM' (W : JetKernelFiniteInputSpace D.p (Q (J + 1))) : (M' W).val = W.val :=
    hM (item4FullChartOfInput (Q (J + 1)) W)
  have hv := hF.map id L hL
  have ht := hT.map id M' hM'
  have he {p : Fin 2 → ℝ × ℝ} (K : KernelRoots p) : K.map id = K := rfl
  simp only [he] at hv ht
  have hv' := item4_paths_toCanonical (Q := Qout) P U hU id (by simpa only [he] using hv)
  obtain ⟨F, hFd, hFval⟩ := hv'
  obtain ⟨T, hTd, hTval⟩ := item4_paths_toCanonical (Q := Qout) P U hU (D.rem (J + 1)) ht
  exact ⟨F, T, fun i => ⟨hFd i, hTd i⟩, fun x hx i => ⟨hFval x hx i, hTval x hx i⟩⟩

end TiltedIsing.Impl.RG.Packet3
