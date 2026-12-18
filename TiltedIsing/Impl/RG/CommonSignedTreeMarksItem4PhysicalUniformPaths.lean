-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PrefixPaths
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorTrimDerivative
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PathReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressPrefix
import TiltedIsing.Impl.RG.JetKernelTrimBound
import Mathlib.Tactic

/-! # Uniform spatial cap for the physical Taylor paths -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The sampled Taylor remainder acts as a continuous linear map with a
spatial cap fixed for all physical charts. Its value is the literal
remainder of the physical chart. -/
theorem physicalItem4_fixedTaylorRem_exists_clm :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ cap →
      ∀ (A : AdaptedInfraredCutoffData) (j : ℕ) {b : ℝ} (hb : 0 < b),
        let D := physicalKernelChart A false
        let s := infraredScale D.shell (j + 1)
        let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        let Q : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ, b, s, hb, hs⟩
        let P : JetKernelTreeNormParameters := ⟨κ, b, s, hb, hs⟩
        ∃ L : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p P,
          ∀ V, (L V).val = D.rem (j + 1) V.val := by
  letI sampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨cS, cap, hcS, hcap, hTrim⟩ := JetKernel.trim_normAt_le
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκCap A j b hb D s hs Q P
  obtain ⟨C₁, C₂, hC₁, _, hTrim⟩ := hTrim κ hκ hκCap
  let A' := physicalNativeShellChart A
  let C := 6 * cS * max C₁ C₂
  have hC : 0 ≤ C := mul_nonneg (by linarith) (zero_le_one.trans (hC₁.trans (le_max_left _ _)))
  have hv := coefficientRgReferenceSampler_valid A' (j + 1)
  have hnorm (V : JetKernel D.p) : (V.trim D.shell (j + 1)).normAt P.κ P.ρ P.s ≤
      ENNReal.ofReal C * V.normAt Q.κ Q.ρ Q.s := by
    have h := hTrim D.shell j hv b D.p V
    rw [V.pretrimNorm_eq_normAt_sqrt_two, ← infraredScale_succ D.shell j] at h
    exact h
  obtain ⟨L, hL⟩ := jetFixedTrim_exists_clm_of_normBound P Q
    (mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ) D.shell (j + 1) hv C hC hnorm
  exact ⟨L, fun V => (hL V).trans (coefficientRgReferenceSampler_trim A' V.val (j + 1))⟩

/-- The actual prescribed prefix has differentiable paths at all its
ordinary addresses. The same degree weight is used on every incoming chart,
with the pretrim half-scale reserve paying for the next field conversion. -/
private theorem physicalItem4_prefixPaths_of_shellControl :
    ∃ cap : ℝ, 0 < cap ∧
    ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
    ∀ (P : Item4Pencil D) (κ b : ℝ) (hκ : 0 < κ) (_ : κ ≤ cap) (hb : 1 ≤ b) (J : ℕ),
    let Q (k : ℕ) : JetKernelTreeNormParameters :=
      ⟨κ, b, infraredScale D.shell k, zero_lt_one.trans_le hb,
        div_pos D.shell.dStar.property (by positivity)⟩
    letI normedInputs (k : ℕ) := instNormedAddCommGroupJetKernelFiniteInputSpace D.p (Q k)
    letI complexInputs (k : ℕ) := instNormedSpaceComplexJetKernelFiniteInputSpace D.p (Q k)
    let E := Item4EndpointCoordinates D.p (Q 0) J
    let a (x : E) := x.pencil P.activity P.relativeActivity P.ratio
    let u (x : E) := P.history + (a x).history
    let V (x : E) := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let g (x : E) := D.item4Pair P.history (u x) P.covarianceDirection (a x).1.covariance
    let O (k : ℕ) (x : E) := D.pairedRootOut (V x) (u x) (g x) k
    ∀ (U : Set E) (R : ℝ), 1 ≤ R → R ≤ Real.sqrt 2 →
    P.V.FiniteAt κ b (infraredScale D.shell 0) → (P.history 0).2 = 0 →
    (∀ k ≤ J, ∃ c₁ cΓ d : ℝ, 0 < d ∧
      Nonempty (JetKernelTreeShellControl (P.basePair k) κ (infraredScale D.shell k) c₁ cΓ) ∧
      Nonempty (JetKernelTreeShellControl (P.covarianceDirection k) κ (infraredScale D.shell k)
        (d * c₁) (d * cΓ))) →
    (∀ k < J, ∀ x ∈ U, let ζ := 1 + (u x (k + 1)).2
      ζ ≠ 0 ∧ ‖ζ⁻¹‖ < R) →
    ∀ k ≤ J,
      KernelRoots.HasDifferentiablePathsOn
        (E := Item4EndpointCoordinates D.p (Q 0) J) U (O k)
        (fun v : JetKernelTreeFullSpace D.p (coefficientRgPretrimParameters (Q k)) => v.val) ∧
      KernelRoots.HasDifferentiablePathsOn
        (E := Item4EndpointCoordinates D.p (Q 0) J) U (fun x => (O k x).map (D.rem (k + 1)))
        (fun v : JetKernelFiniteInputSpace D.p (Q (k + 1)) => v.val) := by
  obtain ⟨cap, hcap, hTrim⟩ := physicalItem4_fixedTaylorRem_exists_clm
  refine ⟨cap, hcap, ?_⟩
  intro A D P κ b hκ hκcap hb J Q E a u V g O U R hR hR₂ hV h₀ hShell hDiv
  letI normedInputs (k : ℕ) := instNormedAddCommGroupJetKernelFiniteInputSpace D.p (Q k)
  letI complexInputs (k : ℕ) := instNormedSpaceComplexJetKernelFiniteInputSpace D.p (Q k)
  letI normedDomain : NormedAddCommGroup E :=
    inferInstanceAs (NormedAddCommGroup (Item4EndpointCoordinates D.p (Q 0) J))
  letI complexDomain : NormedSpace ℂ E :=
    inferInstanceAs (NormedSpace ℂ (Item4EndpointCoordinates D.p (Q 0) J))
  have trim (k : ℕ) (h : KernelRoots.HasDifferentiablePathsOn U (O k)
        (fun v : JetKernelTreeFullSpace D.p (coefficientRgPretrimParameters (Q k)) => v.val)) :
      KernelRoots.HasDifferentiablePathsOn U (fun x => (O k x).map (D.rem (k + 1)))
        (fun v : JetKernelFiniteInputSpace D.p (Q (k + 1)) => v.val) := by
    obtain ⟨L, hL⟩ := hTrim hκ hκcap A k (zero_lt_one.trans_le hb)
    let T : JetKernelTreeFullSpace D.p
        ⟨Real.sqrt 2 * κ, b, infraredScale D.shell (k + 1), (Q k).rho_pos, (Q (k + 1)).scale_pos⟩
        →L[ℂ] JetKernelFiniteInputSpace D.p (Q (k + 1)) :=
      (item4InputChartOfFull (Q (k + 1))).comp L
    have hEq := item4_pretrimAt_eq D κ b (Q k).rho_pos k
    let Pred (Q' : JetKernelTreeNormParameters) : Prop :=
      KernelRoots.HasDifferentiablePathsOn U (O k) (fun v : JetKernelTreeFullSpace D.p Q' => v.val)
    have hi := (congrArg Pred hEq).mp h
    exact hi.map (D.rem (k + 1)) T hL
  intro k hk
  induction k with
  | zero =>
    obtain ⟨_, _, _, hd, ⟨S⟩, ⟨T⟩⟩ := hShell 0 hk
    have h := item4_zeroAddressPaths_of_shellControl P (Q 0) J hκ hb rfl hV h₀ hd S T U
    exact ⟨h, trim 0 h⟩
  | succ k ih =>
    obtain ⟨_, _, _, hd, ⟨S⟩, ⟨T⟩⟩ := hShell (k + 1) hk
    have hk' := Nat.lt_of_succ_le hk
    have h := P.positiveAddresses_hasDifferentiablePaths_of_previous (Q 0) (Q (k + 1))
      hk' rfl hd S T R hR hR₂ U (hDiv k hk') (ih (Nat.le_of_succ_le hk)).2
    exact ⟨h, trim (k + 1) h⟩

/-- The ordinary action and fixed-remainder paths at the conclusion weights
are differentiable on one neighbourhood with the canonical indices of the
production recursion. The stronger input weights pay field normalization. -/
private theorem physicalItem4_canonicalPaths_of_shellControl :
    ∃ cap : ℝ, 0 < cap ∧
    ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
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
  obtain ⟨cap, hc, h⟩ := physicalItem4_prefixPaths_of_shellControl
  refine ⟨cap, hc, ?_⟩
  intro A D P κ b hκ hκcap hb J Qout hs hRate hWeight Q E u U hU R hR hR₂ hV h₀ hShell hDiv
  letI normedInputs (k : ℕ) := instNormedAddCommGroupJetKernelFiniteInputSpace D.p (Q k)
  letI complexInputs (k : ℕ) := instNormedSpaceComplexJetKernelFiniteInputSpace D.p (Q k)
  letI normedDomain : NormedAddCommGroup E :=
    inferInstanceAs (NormedAddCommGroup (Item4EndpointCoordinates D.p (Q 0) J))
  letI complexDomain : NormedSpace ℂ E :=
    inferInstanceAs (NormedSpace ℂ (Item4EndpointCoordinates D.p (Q 0) J))
  obtain ⟨hF, hT⟩ := h A P κ b hκ hκcap hb J U R hR hR₂ hV h₀ hShell hDiv J (Nat.le_refl J)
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

/-- On the activity-scaled ball, the endpoint budget and the
primitive shell controls suffice for differentiability at every ordinary
address. The output weights may be narrowed when choosing the common
normal reserve. See §5.4.1 [`sec:infrared-scales`]. -/
theorem physicalItem4_canonicalPaths_of_endpoint_and_scaledBall :
    ∃ cap : ℝ, 0 < cap ∧
    ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
    ∀ (P : Item4Pencil D) (κ : {x : ℝ // 0 < x}) (b : ℝ) (_ : κ.val ≤ cap)
        (hb : 1 ≤ b) (J : ℕ) (Qout : JetKernelTreeNormParameters) (r : ℝ),
    let Q : JetKernelTreeNormParameters :=
      ⟨κ.val, b, infraredScale D.shell 0, zero_lt_one.trans_le hb,
        div_pos D.shell.dStar.property (by positivity)⟩
    letI normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Q
    letI _complexInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Q
    let E := Item4EndpointCoordinates D.p Q J
    Qout.s = infraredScale D.shell (J + 1) → Qout.κ ≤ κ.val → Qout.ρ ≤ b →
    0 < r → r ≤ 1 → 0 ≤ P.activity → (1 + r) * P.activity ≤ 1 / 96 →
    (∀ k ≤ J, 0 < P.relativeActivity k) →
    (P.history 0).2 = 0 → 1 + P.ratio ≠ 0 →
    (∀ k < J, ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity) →
    (∀ k ≤ J, ∃ c₁ cΓ d : ℝ, 0 < d ∧
      Nonempty (JetKernelTreeShellControl (P.basePair k) κ.val (infraredScale D.shell k) c₁ cΓ) ∧
      Nonempty (JetKernelTreeShellControl (P.covarianceDirection k) κ.val (infraredScale D.shell k)
        (d * c₁) (d * cΓ))) →
    ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
      (ε : ConditionalRGDegreeParameter) (δ : ℝ),
    P.V = (hp ▸ W.toJetKernel) → b ≤ ε.val⁻¹ →
    conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
    ∃ F T : Item4RootIx J → E → JetKernelTreeFullSpace D.p Qout,
      (∀ i, DifferentiableOn ℂ (F i) (ball 0 r) ∧ DifferentiableOn ℂ (T i) (ball 0 r)) ∧
      ∀ x ∈ ball (0 : E) r, ∀ i, (F i x).val = (P.roots x).term i ∧
        (T i x).val = D.rem (J + 1) ((P.roots x).term i) := by
  obtain ⟨cap, hcap, h⟩ := physicalItem4_canonicalPaths_of_shellControl
  refine ⟨cap, hcap, ?_⟩
  intro A D P κ b hκcap hb J Qout r Q E hs hRate hWeight hr hr₁ hε hCap hη h₀ hRef hh
    hShell W hp ε δ hTie hWeightIn hEndpoint
  let H : Hist 0 := fun i => P.history i.val
  have hz : KernelChart.z H = 0 := h₀
  have hNorm := D.firstInput_norm_le_of_endpoint κ b hb ε hWeightIn W hp δ hEndpoint H hz
  rw [D.first_input_eq_endpoint H hz, ← hTie] at hNorm
  have hV : P.V.FiniteAt κ.val b (infraredScale D.shell 0) :=
    hNorm.trans_lt ENNReal.ofReal_lt_top
  letI normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Q
  letI complexInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Q
  letI normedDomain : NormedAddCommGroup E :=
    inferInstanceAs (NormedAddCommGroup (Item4EndpointCoordinates D.p Q J))
  obtain ⟨hR, hR₂, hDiv⟩ := P.scaledIncomingDivisor_of_admissible (Q := Q)
    r hr₁ hε hCap hη h₀ hRef hh
  have hball : (ball (0 : E) r).Nonempty := ⟨0, mem_ball_self hr⟩
  exact h A P κ.val b κ.property hκcap hb J Qout hs hRate hWeight (ball (0 : E) r)
    hball (4 / 3) hR hR₂ hV h₀ hShell hDiv

end TiltedIsing.Impl.RG.Packet3
