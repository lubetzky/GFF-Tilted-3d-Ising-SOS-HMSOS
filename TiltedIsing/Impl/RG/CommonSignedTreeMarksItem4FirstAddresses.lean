-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InitialPaths
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryReserve

import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressPrefix

/-! # The ordinary shell-zero addresses on the full endpoint ball -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item4_reindex_term {p : Fin 2 → ℝ × ℝ} {I A : Type}
    {r : KernelRoots p} {F : I → JetKernel p} {tag : I → Bool}
    (hr : r = ⟨I, F, tag⟩) (hrA : r.Ix = A) (hIA : I = A) (i : A) :
    r.term ((Equiv.cast hrA).symm i) = F ((Equiv.cast hIA).symm i) := by
  subst r
  rfl

/-- On the full parameter domain, each canonical shell-zero root has a
Fréchet-differentiable lift in the pretrim chart. The proof uses the literal
prepared input and its affine covariance, retaining the canonical ordered
carry, unary and branching addresses throughout the domain. -/
theorem Item4Pencil.firstAddresses_hasDifferentiablePaths {D : KernelChart}
    (P : Item4Pencil D) (Q : JetKernelTreeNormParameters) (J : ℕ)
    (hκ : 0 < Q.κ) (hρ : 1 ≤ Q.ρ) (hs : Q.s = infraredScale D.shell 0)
    (hV : P.V.FiniteAt Q.κ Q.ρ Q.s) (h₀ : (P.history 0).2 = 0)
    {c₁ cΓ d : ℝ} (hd : 0 < d)
    (S : JetKernelTreeShellControl (P.basePair 0) Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl (P.covarianceDirection 0) Q.κ Q.s (d * c₁) (d * cΓ)) :
    let E := Item4EndpointCoordinates D.p Q J
    let Qout := coefficientRgPretrimParameters
      { Q with ρ := Q.ρ * 1, rho_pos := mul_pos Q.rho_pos zero_lt_one }
    ∃ F : Item4RootIx 0 → E → JetKernelTreeFullSpace D.p Qout,
      (∀ i, Differentiable ℂ (F i)) ∧
      ∀ x i,
        let a := x.pencil P.activity P.relativeActivity P.ratio
        let u := P.history + a.history
        let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
        let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
        (F i x).val = (D.item4AddressedOut V u g 0).term i := by
  intro E Qout
  let K (x : E) := P.V.add (x.endpoint.smul (P.activity : ℂ))
  let Z : JetKernelFiniteInputSpace D.p Q := 0
  let U (x : E) := (D.initialRoots (K x)).insert Z.val
  let θ (x : E) := (x.pencil P.activity P.relativeActivity P.ratio).1.covariance 0
  have hθ : Differentiable ℂ θ := by
    have hval : θ = fun x => x.2.1 (0 : Fin (J + 1)) / (P.relativeActivity 0 : ℂ) := by
      funext x
      simp only [θ, PrimitivePencilCoordinates.covariance, Item4EndpointCoordinates.pencil,
        dite_eq_left (Nat.zero_lt_succ J)] <;> rfl
    rw [hval]
    have hEval : Differentiable ℂ (fun f : Fin (J + 1) → ℂ => f 0) := differentiable_apply 0
    have hProj : Differentiable ℂ (fun x : E => x.2.1) :=
      differentiable_fst.comp differentiable_snd
    have hCoord : Differentiable ℂ (fun x : E => x.2.1 0) := hEval.comp hProj
    simpa only [div_eq_mul_inv] using hCoord.mul_const ((P.relativeActivity 0 : ℂ)⁻¹)
  have hU : KernelRoots.HasDifferentiablePaths U
      (fun v : JetKernelFiniteInputSpace D.p Q => v.val) :=
    (P.initialRoots_hasDifferentiablePaths Q J hκ hρ hs hV).insert Z
  obtain ⟨I, tag, F, hF, hterm⟩ := KernelRoots.HasDifferentiablePaths.contract_of_shellControl
    Q S T hd 1 zero_lt_one (Real.one_le_sqrt.mpr (by norm_num)) θ hθ U hU
  let a (x : E) := x.pencil P.activity P.relativeActivity P.ratio
  let u (x : E) := P.history + (a x).history
  let g (x : E) := D.item4Pair P.history (u x) P.covarianceDirection (a x).1.covariance
  let R (x : E) := D.pairedRootOut (K x) (u x) (g x) 0
  have hR (x : E) : R x = ⟨I, fun i => (F i x).val, tag⟩ := by
    let H : Hist 0 := fun i => u x i.val
    have hz : KernelChart.z H = 0 := by
      change (P.history 0).2 + 0 = 0
      rw [h₀, add_zero]
    change (D.rootInput H (D.initialRoots (K x))).contract (g x 0) = _
    rw [D.rootInput_zero_eq_insert H hz]
    exact hterm x
  have hIx (x : E) : (R x).Ix = Item4RootIx 0 := D.pairedRootOut_ix (K x) (u x) (g x) 0
  have hI : I = Item4RootIx 0 := (congrArg KernelRoots.Ix (hR 0)).symm.trans (hIx 0)
  refine ⟨fun i => F ((Equiv.cast hI).symm i), fun i => hF _, ?_⟩
  intro x i
  exact (item4_reindex_term (hR x) (hIx x) hI i).symm

/-- Apply the fixed spatial trim to each differentiable shell-zero
address in the actual outgoing chart, for either localization. -/
theorem KernelChart.item4FirstAddresses_hasDifferentiableTrims
    (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell) :
    ∃ cap : ℝ, 0 < cap ∧
      ∀ (P : Item4Pencil D) (Q : JetKernelTreeNormParameters) (J : ℕ),
        0 < Q.κ → Q.κ ≤ cap → ∀ (hρ : 1 ≤ Q.ρ), Q.s = infraredScale D.shell 0 →
        P.V.FiniteAt Q.κ Q.ρ Q.s → (P.history 0).2 = 0 →
        ∀ {c₁ cΓ d : ℝ}, 0 < d →
          JetKernelTreeShellControl (P.basePair 0) Q.κ Q.s c₁ cΓ →
          JetKernelTreeShellControl (P.covarianceDirection 0) Q.κ Q.s (d * c₁) (d * cΓ) →
          let E := Item4EndpointCoordinates D.p Q J
          let s := infraredScale D.shell 1
          let Qout : JetKernelTreeNormParameters := ⟨Q.κ, Q.ρ, s,
            zero_lt_one.trans_le hρ, div_pos D.shell.dStar.property (by positivity)⟩
          ∃ F : Item4RootIx 0 → E → JetKernelTreeFullSpace D.p Qout,
            (∀ i, Differentiable ℂ (F i)) ∧
            ∀ x i,
              let a := x.pencil P.activity P.relativeActivity P.ratio
              let u := P.history + a.history
              let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
              let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
              (F i x).val = D.rem 1 ((D.item4AddressedOut V u g 0).term i) := by
  obtain ⟨cap, hcap, hRem⟩ := D.fixedRem_exists_clm A hS hSh
  refine ⟨cap, hcap, ?_⟩
  intro P Q J hκ hκcap hρ hs hV h₀ c₁ cΓ d hd S T E s Qout
  let Qpre : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * Q.κ, Q.ρ, s, Q.rho_pos, Qout.scale_pos⟩
  have hQ : coefficientRgPretrimParameters
      { Q with ρ := Q.ρ * 1, rho_pos := mul_pos Q.rho_pos zero_lt_one } = Qpre := by
    simp only [coefficientRgPretrimParameters, jetKernelHalfNormParameters, Qpre, s, hs,
      infraredScale_succ, mul_one]
  have hFirst := P.firstAddresses_hasDifferentiablePaths Q J hκ hρ hs hV h₀ hd S T
  dsimp only at hFirst
  rw [hQ] at hFirst
  obtain ⟨F, hF, hVal⟩ := hFirst
  obtain ⟨L, hL⟩ := hRem hκ hκcap 0 hρ
  let L' : JetKernelTreeFullSpace D.p Qpre →L[ℂ] JetKernelTreeFullSpace D.p Qout := L
  refine ⟨fun i x => L' (F i x), fun i => L'.differentiable.comp (hF i), ?_⟩
  intro x i
  exact (hL (F i x)).trans (congrArg (D.rem 1) (hVal x i))

end TiltedIsing.Impl.RG.Packet3
