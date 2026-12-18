-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedReceivingTaylor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionSampledModes
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Plane link sums of the native compensator power at a sampled mode -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Grassmann Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Q[" T "]" => Pt ⧸ torusFirstStepModePeriodLattice T

private theorem hasSum_linkProduct {X : Type*} (f : X → ℂ) (a : ℂ)
    (hf : Summable (fun x => ‖f x‖)) (ha : HasSum f a) (n : ℕ) :
    Summable (fun x : Fin n → X => ‖∏ i, f (x i)‖) ∧
      HasSum (fun x : Fin n → X => ∏ i, f (x i)) (a ^ n) := by
  induction n with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    let p (x : Fin n → X) := ∏ i, f (x i)
    let t (x : Fin (n+1) → X) := ∏ i, f (x i)
    have hprod (x : X × (Fin n → X)) : t (e x) = f x.1 * p x.2 := by
      simp only [t, Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, p]
    have habs : Summable (fun x : X × (Fin n → X) => ‖f x.1 * p x.2‖) :=
      hf.mul_norm ih.1
    have hsum : HasSum (fun x : X × (Fin n → X) => f x.1 * p x.2) (a * a ^ n) :=
      HasSum.mul ha ih.2 habs.of_norm
    rw [pow_succ']
    exact ⟨e.summable_iff.mp (habs.congr (fun x => congrArg norm (hprod x).symm)),
      e.hasSum_iff.mp (hsum.congr_fun hprod)⟩

/-- One signed relative plane link tested at a physical torus momentum. -/
@[expose] noncomputable def uvTaggedPlaneLink {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (i : Fin G.modes) (x : Pt) : ℂ :=
  let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
    (G.flavorTwist O) (G.grid i)
  let w := (G.grid i).1
  let P := sourceFastSetup S.family S.member
  let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  Neg.neg ((∑ η : Option (Fin 2), lastMode_compensatingJetCoefficient P w η *
    g.value ((jetBlackLabel w, JetMultiIndex.zero),x)
      ((jetWhiteLabel w, η.elim JetMultiIndex.zero JetMultiIndex.unit),0)) *
    Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ)))

/-- At a fixed sampled mode, the actual signed compensator power of every
order is the absolutely convergent sum of the ordered pinned plane links.
Each displacement is measured from the preceding vertex, so the path
has no free translation. The same power occurs in the original receiving
test and, with one integrated diagonal, in a native covariance entry. -/
theorem uvTaggedImagePower_hasSum_planeLinks_of_memberReserves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (i : Fin G.modes) (n : ℕ) :
    let P := sourceFastSetup S.family S.member
    let link := uvTaggedPlaneLink G S O i
    let a := physicalTorusUVIntegratedDiagonal G O 0 i *
      witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
    Summable (fun x : Fin n → Pt => ‖∏ j, link (x j)‖) ∧
      HasSum (fun x : Fin n → Pt => ∏ j, link (x j)) ((-a) ^ n) := by
  intro P link a
  obtain ⟨habs, hsum⟩ := physicalT3_uvCorrectionLine_hasSum_sampled G S O hO hM i
  have hfactor : physicalTorusUVJetFactor G S O 0 i - 1 = a := by
    simp only [physicalTorusUVJetFactor, a, P, add_sub_cancel_left]
  exact hasSum_linkProduct link (-a)
    (by simpa only [link, uvTaggedPlaneLink, neg_mul, norm_neg] using habs)
    (by
      rw [← hfactor]
      exact hsum.neg.congr_fun (fun _ => rfl)) n

/-- At the original ordered receiving site the normalized Taylor coefficient
is tested with the absolutely summed relative plane links at each sampled
mode. The local zero-order term is the empty product, and the two
physical mode masks stay in the test. -/
theorem uvTaggedReceivingCoefficient_iteratedDeriv_eq_planeLinks_of_memberReserves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (c : Fin 2) (q : X[T]) (α : Fin 4) (x : Q[T]) (n : ℕ) :
    let d (i : Fin G.modes) := ∑' r : Fin n → Pt, ∏ j, uvTaggedPlaneLink G S O i (r j)
    let P := G.projection (physicalNativeShellChart (movingNativeChart O)) 0
    let v := physicalT3OuterProjectedSite G O c q
    (n.factorial : ℂ)⁻¹ *
      iteratedDeriv n (fun z => uvTaggedReceivingCoefficient G S O z c q α x) 0 =
      physicalT3AssignedSiteReadout G (P (physicalTorusFieldDiagonalScaling d v)) α x := by
  intro d P v
  let a (i : Fin G.modes) := physicalTorusUVIntegratedDiagonal G O 0 i *
    witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  have hd : d = fun i => (-a i) ^ n :=
    funext fun i => (uvTaggedImagePower_hasSum_planeLinks_of_memberReserves G S O hO hM i n).2.tsum_eq
  have hp : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [hd, uvTaggedReceivingCoefficient_iteratedDeriv G S O c q α x n, ← mul_assoc,
    inv_mul_cancel₀ hp, one_mul]

/-- The native selected and residual covariance entries use the same signed
plane link sums. The bare fast entry is present at order zero, while the
integrated diagonal before the compensator links stays in every order. -/
theorem uvTaggedSiteCovariance_iteratedDeriv_eq_planeLinks_of_memberReserves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i j : Fin (Fintype.card X[T])) (n : ℕ) :
    let c := physicalTorusUVIntegratedDiagonal G O 0
    let f := ((firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p)).comp
      (physicalTorusUVSiteLift cut G.twist r out)
    let colour := torusFirstStepGeneratorColorEquiv G.modes
    let b := (colour (f (blackVector i))).1
    let w := (colour (f (whiteVector j))).2
    let A := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist i j
    (n.factorial : ℂ)⁻¹ *
      iteratedDeriv n (fun z => uvTaggedSiteCovariance G S O cut r out z i j) 0 =
      (if n = 0 then A else 0) +
        ∑ u, b u * c u * w u * (∑' t : Fin n → Pt, ∏ l, uvTaggedPlaneLink G S O u (t l)) := by
  intro c f colour b w A
  have hp : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [uvTaggedSiteCovariance_iteratedDeriv G S O cut r out i j n, ← mul_assoc,
    inv_mul_cancel₀ hp, one_mul]
  simp only [(uvTaggedImagePower_hasSum_planeLinks_of_memberReserves G S O hO hM _ n).2.tsum_eq,
    A, b, w, c, colour, f]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
