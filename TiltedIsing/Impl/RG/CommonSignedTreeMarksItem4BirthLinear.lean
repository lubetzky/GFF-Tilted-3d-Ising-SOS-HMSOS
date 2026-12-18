-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear

/-! # Linear representatives of the canonical birth kernels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The addressed unary birth is homogeneous in the covariance direction,
with its selected occurrence and outgoing field units fixed. -/
theorem wickFreshSelfRoot_smul_direction {p : Fin 2 → ℝ × ℝ} {I : Type}
    (g dg : JetKernelOneStepPairingData p) (s : ℝ) (ζ c : ℂ) (K : I → JetKernel p)
    (i : FreshSelfMarkIndex I) :
    wickFreshSelfRoot g (rescalePairing dg c) s ζ K i =
      (wickFreshSelfRoot g dg s ζ K i).smul c :=
  wickMarkedRoot_smul_direction g dg s ζ c _ _ _ _

/-- Evaluation of a covariance direction, including its activity scaling,
is linear on the full independent coordinate space. -/
noncomputable def Item4Pencil.covarianceAmplitudeLinear {D : KernelChart}
    {Q : JetKernelTreeNormParameters} {J : ℕ} (P : Item4Pencil D) (k : ℕ) :
    Item4EndpointCoordinates D.p Q J →ₗ[ℂ] ℂ where
  toFun v := (v.pencil P.activity P.relativeActivity P.ratio).1.covariance k
  map_add' v w := by
    simp only [Item4EndpointCoordinates.pencil, PrimitivePencilCoordinates.covariance]
    split <;> simp [add_div]
  map_smul' c v := by
    simp only [Item4EndpointCoordinates.pencil, PrimitivePencilCoordinates.covariance]
    split <;> simp [mul_div_assoc]

/-- Every actual unary or branching covariance birth has an algebraic
linear representative on the full direction space at a fixed base point.
In the sine chart the scalar factors out of the signed complete-label sum. -/
theorem Item4Pencil.item4_covarianceBirth_exists_linear {D : KernelChart}
    {Q : JetKernelTreeNormParameters} {J : ℕ} (P : Item4Pencil D)
    (x : Item4EndpointCoordinates D.p Q J) (k : ℕ) :
    (∀ i : Item4SeedIx D.loc k .unary,
      ∃ L : Item4EndpointCoordinates D.p Q J →ₗ[ℂ] JetKernel D.p,
        ∀ v, L v = (P.seed x v k .unary).term i) ∧
    (∀ i : Item4SeedIx D.loc k .branch,
      ∃ L : Item4EndpointCoordinates D.p Q J →ₗ[ℂ] JetKernel D.p,
        ∀ v, L v = (P.seed x v k .branch).term i) := by
  let E := Item4EndpointCoordinates D.p Q J
  let A : E →ₗ[ℂ] ℂ := P.covarianceAmplitudeLinear k
  let a := x.pencil P.activity P.relativeActivity P.ratio
  let u := P.history + a.history
  let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
  let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
  let Z (c : Item4BirthChannel) (i : Item4SeedIx D.loc k c) :=
    (D.item4Seed V (JetKernel.zero D.p) u 0 g P.covarianceDirection k c).term i
  have hLinear (c : Item4BirthChannel) (i : Item4SeedIx D.loc k c) (K : JetKernel D.p)
      (hK : ∀ v : E, (P.seed x v k c).term i = K.smul (A v)) :
      ∃ L : E →ₗ[ℂ] JetKernel D.p, ∀ v, L v = (P.seed x v k c).term i :=
    ⟨A.smulRight K, fun v => (hK v).symm⟩
  constructor
  · intro i
    apply hLinear .unary i (Z .unary i)
    intro v
    cases k with
    | zero =>
      dsimp only [Item4Pencil.seed, Z, KernelChart.item4Seed]
      exact wickFreshSelfRoot_smul_direction _ _ _ _ (A v) _ _
    | succ k =>
      dsimp only [Item4Pencil.seed, Z, KernelChart.item4Seed]
      exact wickFreshSelfRoot_smul_direction _ _ _ _ (A v) _ _
  · intro i
    apply hLinear .branch i (Z .branch i)
    intro v
    cases k with
    | zero =>
      dsimp only [Item4Pencil.seed, Z, KernelChart.item4Seed]
      exact wickMarkedRoot_smul_direction _ _ _ _ (A v) _ _ _ _
    | succ k =>
      rcases D with ⟨p, shell, sampler, loc, mult, unitJet, unit_ne⟩
      cases loc <;>
        dsimp only [Item4Pencil.seed, Z, KernelChart.item4Seed] <;>
        exact wickMarkedRoot_smul_direction _ _ _ _ (A v) _ _ _ _

end TiltedIsing.Impl.RG.Packet3
