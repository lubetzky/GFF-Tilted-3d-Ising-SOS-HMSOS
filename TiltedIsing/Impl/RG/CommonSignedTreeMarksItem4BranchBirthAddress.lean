-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear

/-! # Positive branching covariance births in the primitive field units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The Taylor branch of the canonical birth index keeps the ordinary
ordered tuple, the complete label and the selected Wick occurrence. -/
noncomputable def item4TaylorBranchBirthEquiv (D : KernelChart) (k : ℕ) (hD : D.loc = .taylor) :
    Item4SeedIx D.loc (k + 1) .branch ≃ PlainBranchMarkIndex (Item4PositiveInputIx k) :=
  Equiv.cast (congrArg (fun l => Item4SeedIx l (k + 1) .branch) hD)

/-- The sine branch of the canonical birth index also keeps its signed
child component at each ordered slot. -/
noncomputable def item4SineBranchBirthEquiv (D : KernelChart) (k : ℕ) (hD : D.loc = .sine) :
    Item4SeedIx D.loc (k + 1) .branch ≃ FreshBranchMarkIndex (Item4RootIx k) :=
  Equiv.cast (congrArg (fun l => Item4SeedIx l (k + 1) .branch) hD)

/-- The Taylor branching birth is evaluated using the ordinary old-unit
covariance and the actual complete address on the moving pencil. -/
theorem Item4Pencil.item4_taylorBranchBirth_eq_of_oldUnits {D : KernelChart} {J : ℕ}
    {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (hD : D.loc = .taylor)
    (x v : Item4EndpointCoordinates D.p Q J) (k : ℕ)
    (i : PlainBranchMarkIndex (Item4PositiveInputIx k)) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let d := v.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let gOld := (P.basePair (k + 1)).perturb (P.covarianceDirection (k + 1)) (a.1.covariance (k + 1))
    let H : Hist (k + 1) := fun l => u l.val
    let ζ := 1 + KernelChart.z H
    let R := (D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g k).map (D.rem (k + 1))
    ζ ≠ 0 →
    (P.seed x v (k + 1) .branch).term ((item4TaylorBranchBirthEquiv D k hD).symm i) =
      wickMarkedRoot gOld (rescalePairing (P.covarianceDirection (k + 1)) (d.1.covariance (k + 1)))
        (infraredScale D.shell (k + 1)) ζ i.1.2.1.family i.1.2.1.mask
        (fun l => (D.taylorMarkInput H R).term (i.1.2.2 l)) i.2 := by
  cases D with
  | mk p shell sampler loc mult unitJet unit_ne =>
    change loc = .taylor at hD
    subst loc
    intro a d u g gOld H ζ R hζ
    have hg : g (k + 1) = rescalePairing gOld ζ := rfl
    change wickMarkedRoot (rescalePairing (g (k + 1)) ζ⁻¹) _ _ ζ i.1.2.1.family i.1.2.1.mask
      _ i.2 = _
    rw [hg, item4_rescalePairing_cancel gOld ζ hζ]
    rfl

/-- The sine branching birth exposes its scalar covariance amplitude
only after the signed value at its complete address is formed. -/
theorem Item4Pencil.item4_sineBranchBirth_eq_smul_of_oldUnits {D : KernelChart} {J : ℕ}
    {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (hD : D.loc = .sine)
    (x v : Item4EndpointCoordinates D.p Q J) (k : ℕ)
    (i : FreshBranchMarkIndex (Item4RootIx k)) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let d := v.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let gOld := (P.basePair (k + 1)).perturb (P.covarianceDirection (k + 1)) (a.1.covariance (k + 1))
    let H : Hist (k + 1) := fun l => u l.val
    let ζ := 1 + KernelChart.z H
    let R := (D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g k).map (D.rem (k + 1))
    ζ ≠ 0 →
    (P.seed x v (k + 1) .branch).term ((item4SineBranchBirthEquiv D k hD).symm i) =
      (wickMarkedRoot gOld (P.covarianceDirection (k + 1))
        (infraredScale D.shell (k + 1)) ζ i.1.2.1.family i.1.2.1.mask
        (fun l => D.sineInputComponent H R (i.1.2.2 l) (i.2.1 l)) i.2.2).smul
          (d.1.covariance (k + 1)) := by
  cases D with
  | mk p shell sampler loc mult unitJet unit_ne =>
    change loc = .sine at hD
    subst loc
    intro a d u g gOld H ζ R hζ
    have hg : g (k + 1) = rescalePairing gOld ζ := rfl
    change wickMarkedRoot (rescalePairing (g (k + 1)) ζ⁻¹) _ _ ζ i.1.2.1.family i.1.2.1.mask
      _ i.2.2 = _
    rw [hg, item4_rescalePairing_cancel gOld ζ hζ]
    exact wickMarkedRoot_smul_direction gOld (P.covarianceDirection (k + 1))
      (infraredScale shell (k + 1)) ζ (d.1.covariance (k + 1)) i.1.2.1.family i.1.2.1.mask _ i.2.2

end TiltedIsing.Impl.RG.Packet3
