-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InitialPaths
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalReplacementEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuffixLinear

import TiltedIsing.Impl.RG.JetKernelPropagatorMarksDatumPath
import Mathlib.Tactic

/-! # Linear representatives of endpoint and history births -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Evaluation of the independent history direction at a positive shell,
including activity scaling and the zero extension. -/
noncomputable def Item4Pencil.historyDirectionLinear {D : KernelChart}
    {Q : JetKernelTreeNormParameters} {J : ℕ} (P : Item4Pencil D) (k : ℕ) :
    Item4EndpointCoordinates D.p Q J →ₗ[ℂ] JetFlowLocalVector × ℂ where
  toFun v := (v.pencil P.activity P.relativeActivity P.ratio).history (k + 1)
  map_add' v w := by
    simp only [Item4EndpointCoordinates.pencil, Item4Coordinates.history]
    split <;> simp [smul_add]
  map_smul' c v := by
    simp only [Item4EndpointCoordinates.pencil, Item4Coordinates.history]
    split <;> simp [smul_comm (P.activity : ℂ) c]

/-- The local mass and slope insertion and the quartic insertion are
linear in the direction while the field conversion is held at its base point. -/
theorem Item4Pencil.item4_localInputVariation_exists_linear {D : KernelChart}
    {Q : JetKernelTreeNormParameters} {J : ℕ} (P : Item4Pencil D)
    (x : Item4EndpointCoordinates D.p Q J) (k : ℕ) (i : Bool) :
    ∃ L : Item4EndpointCoordinates D.p Q J →ₗ[ℂ] JetKernel D.p,
      ∀ v, L v = P.localInputVariation k x v i := by
  let E := Item4EndpointCoordinates D.p Q J
  let A : E →ₗ[ℂ] JetFlowLocalVector × ℂ := P.historyDirectionLinear k
  let u := P.history + (x.pencil P.activity P.relativeActivity P.ratio).history
  let ζ := 1 + (u (k + 1)).2
  let q := (u (k + 1)).1.2.2
  cases i
  · let Q' : JetKernelTreeNormParameters :=
      ⟨0, 1, infraredScale D.shell (k + 1), zero_lt_one, div_pos D.shell.dStar.property (by positivity)⟩
    obtain ⟨F, hF⟩ := D.item4Embed_exists_clm Q' (k + 1) rfl
    let B : E →ₗ[ℂ] JetFlowLocalVector :=
      { toFun := fun v => ((A v).1.1, (A v).1.2.1, 0)
        map_add' v w := by rw [map_add]; simp [Prod.mk_add_mk]
        map_smul' c v := by rw [map_smul]; simp }
    let L : E →ₗ[ℂ] JetKernel D.p :=
      { toFun := fun v => (F (B v)).val
        map_add' v w := by rw [map_add, map_add]; rfl
        map_smul' c v := by rw [map_smul, map_smul]; rfl }
    exact ⟨L, fun v => hF (B v)⟩
  · let B : E →ₗ[ℂ] ℂ :=
      { toFun := fun v => ζ ^ 2 * (A v).1.2.2 + 2 * ζ * q * (A v).2
        map_add' v w := by
          rw [map_add]
          simp only [Prod.fst_add, Prod.snd_add]
          ring
        map_smul' c v := by
          rw [map_smul]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring }
    refine ⟨B.smulRight (jetLocalQuartic D.p 1), fun v => ?_⟩
    apply JetKernel.ext_value
    funext n a y
    change ((jetLocalQuartic D.p 1).smul (B v)).value n a y =
      (jetLocalQuartic D.p (B v)).value n a y
    simp only [JetKernel.smul, jetLocalQuartic, JetKernel.onsite]
    split_ifs <;> ring

/-- A ratio birth is the same signed ordinary address multiplied by the
derivative of its degree factor. The degree multiplier depends linearly on
the incoming ratio direction. -/
theorem Item4Pencil.item4_ratioBirth_exists_linear {D : KernelChart}
    {Q : JetKernelTreeNormParameters} {J : ℕ} (P : Item4Pencil D)
    (x : Item4EndpointCoordinates D.p Q J) (k : ℕ) (i : Item4RootIx (k + 1)) :
    ∃ L : Item4EndpointCoordinates D.p Q J →ₗ[ℂ] JetKernel D.p,
      ∀ v, L v = (P.seed x v (k + 1) .endpoint).term (.inr i) := by
  let E := Item4EndpointCoordinates D.p Q J
  let A : E →ₗ[ℂ] ℂ := (LinearMap.snd ℂ JetFlowLocalVector ℂ).comp (P.historyDirectionLinear k)
  let a := x.pencil P.activity P.relativeActivity P.ratio
  let u := P.history + a.history
  let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
  let O := D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g (k + 1)
  let ζ := 1 + (u (k + 1)).2
  let K := (O.term i).degreeMultiply (fun m => -(m : ℂ) / ζ)
  refine ⟨A.smulRight K, fun v => ?_⟩
  apply JetKernel.ext_value
  funext n l y
  change A v * ((-(↑(n / 2) : ℂ) / ζ) * (O.term i).value n l y) =
    (-(↑(n / 2) : ℂ) * A v / ζ) * (O.term i).value n l y
  ring

/-- The shell-zero endpoint replacement is linear on the full endpoint
space. The signed contraction uses the fixed ordinary siblings. -/
theorem Item4Pencil.item4_firstEndpointBirth_exists_linear_of_finiteAt {D : KernelChart}
    {Q : JetKernelTreeNormParameters} {J : ℕ} (P : Item4Pencil D)
    (x : Item4EndpointCoordinates D.p Q J)
    (hκ : 0 < Q.κ) (hρ : 1 ≤ Q.ρ) (hs : Q.s = infraredScale D.shell 0)
    (c₁ cΓ : ℝ) :
    let E := Item4EndpointCoordinates D.p Q J
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let U := D.rootInput (j := 0) (fun j => u j.val) (D.initialRoots V)
    JetKernelTreeShellControl (g 0) Q.κ Q.s c₁ cΓ →
    (∀ i, (U.term i).FiniteAt Q.κ Q.ρ Q.s) →
    ∀ i : Item4SeedIx D.loc 0 .endpoint,
      ∃ L : E →ₗ[ℂ] JetKernel D.p, ∀ v, L v = (P.seed x v 0 .endpoint).term i := by
  intro E a u g V U S hU i
  let F := JetKernelFiniteInputSpace D.p Q
  let A : E →L[ℂ] F := (P.activity : ℂ) • Item4EndpointCoordinates.endpointCLM Q J hκ.le
  obtain ⟨G, hG⟩ := D.item4InitialRoots_exists_clm Q hκ hρ hs
  let B (i : Bool) : E →L[ℂ] F := (G i).comp A
  let L (i : Bool) : E →ₗ[ℂ] JetKernel D.p :=
    { toFun := fun v => (B i v).val
      map_add' v w := by rw [map_add]; rfl
      map_smul' c v := by rw [map_smul]; rfl }
  have hL (i : Bool) (v : E) :
      L i v = (D.initialRoots (v.endpoint.smul (P.activity : ℂ))).term i :=
    hG (A v) i
  obtain ⟨T, hT⟩ := U.item4_endpointMarkedContract_linear_of_finiteAt S Q.rho_pos
    L hU (fun j v => (B j v).property) i
  exact ⟨T, fun v => (hT v).trans (congrArg (fun f => U.endpointMarkedContract (g 0) f i)
    (funext fun j => hL j v))⟩

/-- The local positive-shell address uses exactly the normalized linear
replacement in its distinguished child slot. -/
theorem Item4Pencil.item4_localBirth_exists_linear_of_finiteAt {D : KernelChart}
    {Q : JetKernelTreeNormParameters} {J : ℕ} (P : Item4Pencil D)
    (x : Item4EndpointCoordinates D.p Q J) (k : ℕ) (κ b c₁ cΓ : ℝ) (hb : 0 < b) :
    let E := Item4EndpointCoordinates D.p Q J
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let H : Hist (k + 1) := fun j => u j.val
    let ζ := 1 + KernelChart.z H
    let R := (D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g k).map (D.rem (k + 1))
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let s := infraredScale D.shell (k + 1)
    ζ ≠ 0 →
    JetKernelTreeShellControl (g (k + 1)) κ s c₁ cΓ →
    (∀ j, (U.term j).FiniteAt κ b s) →
    (∀ j v, ((P.localInputVariation k x v j).normalize ζ).FiniteAt κ b s) →
    ∀ i : SingleMarkStepIx (Item4RootIx k) Bool,
      ∃ L : E →ₗ[ℂ] JetKernel D.p, ∀ v, L v = (P.seed x v (k + 1) .endpoint).term (.inl i) := by
  intro E a u g H ζ R U s hζ S hU hDir i
  choose L hL using P.item4_localInputVariation_exists_linear x k
  let T (j : Bool) := (jetPropagatorMarkNormalizeLinear D.p ζ).comp (L j)
  have hT (j : Bool) (v : E) : T j v = (P.localInputVariation k x v j).normalize ζ :=
    congrArg (fun K : JetKernel D.p => K.normalize ζ) (hL j v)
  obtain ⟨F, hF⟩ := U.item4_endpointMarkedContract_linear_of_finiteAt S hb
    T hU (fun j v => (hT j v).symm ▸ hDir j v) i
  refine ⟨F, fun v => ?_⟩
  calc
    F v = U.endpointMarkedContract (g (k + 1)) (fun j => T j v) i := hF v
    _ = U.endpointMarkedContract (g (k + 1))
        (fun j => (P.localInputVariation k x v j).normalize ζ) i :=
      congrArg (fun f => U.endpointMarkedContract (g (k + 1)) f i) (funext fun j => hT j v)
    _ = _ := (P.item4_localBirth_eq_prepared x v k i hζ).symm

end TiltedIsing.Impl.RG.Packet3
