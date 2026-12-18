-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositivePaths

import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressPrefix

/-! # Differentiability of the ordinary paths at every visited shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item4_zeroAddressPaths_of_shellControl
    {D : KernelChart} (P : Item4Pencil D) (Q : JetKernelTreeNormParameters) (J : ℕ)
    (hκ : 0 < Q.κ) (hb : 1 ≤ Q.ρ) (hs : Q.s = infraredScale D.shell 0)
    (hV : P.V.FiniteAt Q.κ Q.ρ Q.s) (h₀ : (P.history 0).2 = 0)
    {c₁ cΓ d : ℝ} (hd : 0 < d)
    (S : JetKernelTreeShellControl (P.basePair 0) Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl (P.covarianceDirection 0) Q.κ Q.s (d * c₁) (d * cΓ))
    (U : Set (Item4EndpointCoordinates D.p Q J)) :
    let E := Item4EndpointCoordinates D.p Q J
    let a (x : E) := x.pencil P.activity P.relativeActivity P.ratio
    let u (x : E) := P.history + (a x).history
    let V (x : E) := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let g (x : E) := D.item4Pair P.history (u x) P.covarianceDirection (a x).1.covariance
    KernelRoots.HasDifferentiablePathsOn U (fun x => D.pairedRootOut (V x) (u x) (g x) 0)
      (fun v : JetKernelTreeFullSpace D.p (coefficientRgPretrimParameters Q) => v.val) := by
  intro E a u V g
  let Z : JetKernelFiniteInputSpace D.p Q := 0
  let K (x : E) := (D.initialRoots (V x)).insert Z.val
  let θ (x : E) := (a x).1.covariance 0
  have hθ : Differentiable ℂ θ := P.covariance_differentiable (Q := Q) (Nat.zero_le J)
  have hK := (P.initialRoots_hasDifferentiablePaths Q J hκ hb hs hV).insert Z
  obtain ⟨I, tag, F, hF, hVal⟩ := hK.contract_of_shellControl Q S T hd 1 zero_lt_one
    (Real.one_le_sqrt.mpr (by norm_num)) θ hθ K
  have he : coefficientRgPretrimParameters
      { Q with ρ := Q.ρ * 1, rho_pos := mul_pos Q.rho_pos zero_lt_one } =
      coefficientRgPretrimParameters Q := by simp
  let Claim (T : JetKernelTreeNormParameters) : Prop :=
    KernelRoots.HasDifferentiablePathsOn U (fun x => D.pairedRootOut (V x) (u x) (g x) 0)
      (fun v : JetKernelTreeFullSpace D.p T => v.val)
  apply (congrArg Claim he).mp
  refine ⟨I, tag, F, fun i => (hF i).differentiableOn, ?_⟩
  intro x hx
  let H : Hist 0 := fun i => u x i.val
  have hz : KernelChart.z H = 0 := by
    change (P.history 0).2 + 0 = 0
    rw [h₀, add_zero]
  change (D.rootInput H (D.initialRoots (V x))).contract (g x 0) = _
  rw [D.rootInput_zero_eq_insert H hz]
  exact hVal x

private theorem item4_pretrimAt_eq (D : KernelChart) (κ b : ℝ) (hb : 0 < b) (k : ℕ) :
    coefficientRgPretrimParameters (⟨κ, b, infraredScale D.shell k, hb,
      div_pos D.shell.dStar.property (by positivity)⟩ : JetKernelTreeNormParameters) =
      ⟨Real.sqrt 2 * κ, b, infraredScale D.shell (k + 1), hb,
        div_pos D.shell.dStar.property (by positivity)⟩ := by
  simp only [coefficientRgPretrimParameters, jetKernelHalfNormParameters, infraredScale_succ]

/-- The actual prescribed prefix has differentiable paths at all its
ordinary addresses. The same degree weight is used on every incoming chart,
with the pretrim half-scale reserve paying for the next field conversion. -/
theorem KernelChart.item4PrefixPaths_of_shellControl
    (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell) :
    ∃ cap : ℝ, 0 < cap ∧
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
  obtain ⟨cap, hcap, hTrim⟩ := D.fixedRem_exists_clm A hS hSh
  refine ⟨cap, hcap, ?_⟩
  intro P κ b hκ hκcap hb J Q E a u V g O U R hR hR₂ hV h₀ hShell hDiv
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
    obtain ⟨L, hL⟩ := hTrim hκ hκcap k hb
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

end TiltedIsing.Impl.RG.Packet3
