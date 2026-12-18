-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionModeWave
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedSampledLinks
import Mathlib.Tactic.Abel

/-! # Signed plane-section omissions of a pinned reciprocal column -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Matrix

/-- The first step from a retained jet to a site outside the section, with
the complete plane wave at that site. The start remains a single fixed jet. -/
@[expose] noncomputable def physicalT3UVSectionExit
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) (black : Bool)
    (test : JetLeg × Pt → ℂ) (i : Fin m) : ℂ :=
  ∑' y : {y : JetLeg × Pt // y.2 ∉ V},
    physicalT3UVPlaneInsertion P O black (physicalT3CorrectionSectionCoord ix i) y.val *
      test y.val

private theorem eigenwave_power_eq_section_add_exit {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℂ) (v exit : Fin m → ℂ) (a : ℂ)
    (h : a • v = M *ᵥ v + exit) (n : ℕ) :
    a ^ n • v = (M ^ n) *ᵥ v +
      ∑ k : Fin n, a ^ (n - (k.val + 1)) • ((M ^ k.val) *ᵥ exit) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : a ^ (n+1) • v = M *ᵥ (a ^ n • v) + a ^ n • exit := by
      rw [Matrix.mulVec_smul, ← smul_add, ← h, smul_smul, pow_succ]
    rw [hstep, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ' M n, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Matrix.one_mulVec]
    rw [Matrix.mulVec_sum]
    have htail :
        (∑ k : Fin n, M *ᵥ (a ^ (n - (k.val + 1)) • ((M ^ k.val) *ᵥ exit))) =
          ∑ k : Fin n, a ^ (n + 1 - (k.succ.val + 1)) • ((M ^ k.succ.val) *ᵥ exit) := by
      apply Finset.sum_congr rfl
      intro k _
      have hk : n + 1 - (k.succ.val + 1) = n - (k.val + 1) := by
        simp only [Fin.val_succ]
        omega
      rw [hk, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Fin.val_succ, pow_succ']
    rw [htail]
    abel

/-- The native finite-section power on a charged wave differs from its
full-plane eigenvalue power by the signed sum over first exits. Before
the exit the power uses the original finite matrix, and after it the
complete signed plane power is evaluated by its eigenvalue. -/
theorem physicalT3_uvSectionPower_eq_full_sub_firstExits
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (black : Bool) (w : Fin 2) (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi)
    (n : ℕ) (i : Fin m) :
    let M := physicalT3NeumannInsertion (vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)
      (vacuumPlanarSpatial_windowCompensator P V ix) black
    let test := physicalT3UVModeWave black w q
    let v := test ∘ physicalT3CorrectionSectionCoord ix
    let a := -(vacuumPlanarSectionDiagonal O 0 w q * vacuumPlanarSectionJet P w q)
    let exit := physicalT3UVSectionExit P O ix black test
    ((M ^ n) *ᵥ v) i =
      a ^ n * v i - ∑ k : Fin n, a ^ (n - (k.val + 1)) * (((M ^ k.val) *ᵥ exit) i) := by
  intro M test v a exit
  let W : Finset (JetLeg × Pt) := Finset.univ.product V
  let e : Fin m ≃ W := ix.trans
    { toFun := fun p => ⟨(p.1,p.2.val), Finset.mem_product.mpr ⟨Finset.mem_univ _,p.2.property⟩⟩
      invFun := fun p => (p.val.1,⟨p.val.2,(Finset.mem_product.mp p.property).2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h (a₀ : Fin m) :
      a * v a₀ = (M *ᵥ v) a₀ + exit a₀ := by
    let x := physicalT3CorrectionSectionCoord ix a₀
    let f (y : JetLeg × Pt) := physicalT3UVPlaneInsertion P O black x y * test y
    have hfull : HasSum f (a * v a₀) :=
      physicalT3_uvPlaneInsertion_hasSum_modeWave P O hM hC black w q hq x
    have hmem (y : JetLeg × Pt) : y ∉ W ↔ y.2 ∉ V := by simp [W]
    have he : (∑' y : {y : JetLeg × Pt // y ∉ W}, f y.val) = exit a₀ := by
      exact (Equiv.subtypeEquivRight hmem).tsum_eq (fun y => f y.val)
    have hm : (M *ᵥ v) a₀ = ∑ y ∈ W, f y := by
      simp only [Matrix.mulVec, dotProduct, M, physicalT3_sectionNeumannInsertion_eq_plane]
      calc
        _ = ∑ y : W, f y.val := e.sum_comp (fun y => f y.val)
        _ = ∑ y ∈ W, f y := Finset.sum_coe_sort W f
    rw [hm, ← he, hfull.summable.sum_add_tsum_subtype_compl W, hfull.tsum_eq]
  have hvec : a • v = M *ᵥ v + exit := funext h
  have hpow := congrFun (eigenwave_power_eq_section_add_exit M v exit a hvec n) i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply] at hpow
  exact eq_sub_iff_add_eq.mpr hpow.symm

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- At the physical sampled momentum the completed relative-link coefficient
and the native finite plane section differ by exactly the signed first exits.
This identity holds in either charge and at any fixed section start. -/
theorem physicalT3_uvSectionPower_add_firstExits_eq_sampledLinks
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (black : Bool) (u : Fin G.modes) (n : ℕ) (i : Fin m) :
    let P := sourceFastSetup S.family S.member
    let q := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (G.grid u)
    let M := physicalT3NeumannInsertion (vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)
      (vacuumPlanarSpatial_windowCompensator P V ix) black
    let test := physicalT3UVModeWave black (G.grid u).1 q
    let v := test ∘ physicalT3CorrectionSectionCoord ix
    let a := -(physicalTorusUVJetFactor G S O 0 u - 1)
    let exit := physicalT3UVSectionExit P O ix black test
    ((M ^ n) *ᵥ v) i + (∑ k : Fin n, a ^ (n - (k.val + 1)) * (((M ^ k.val) *ᵥ exit) i)) =
      (∑' path : Fin n → Pt, ∏ k, uvTaggedPlaneLink G S O u (path k)) * v i := by
  intro P q M test v a exit
  have hd := vacuumPlanarSpatial_fieldGridDenominator_eq_jetFactor G S O hO 0 u
  change 1 + vacuumPlanarSectionDiagonal O 0 (G.grid u).1 q *
    vacuumPlanarSectionJet P (G.grid u).1 q = physicalTorusUVJetFactor G S O 0 u at hd
  have ha : -(vacuumPlanarSectionDiagonal O 0 (G.grid u).1 q *
      vacuumPlanarSectionJet P (G.grid u).1 q) = a := by
    rw [show a = -(physicalTorusUVJetFactor G S O 0 u - 1) from rfl, ← hd, add_sub_cancel_left]
  have hs := physicalT3_uvSectionPower_eq_full_sub_firstExits P O hR hC ix black (G.grid u).1 q
    (infraredCharacterMomentum_mem _) n i
  dsimp only at hs
  rw [ha] at hs
  have hr := (uvTaggedImagePower_hasSum_planeLinks_of_memberReserves G S O hO hR u n).2.tsum_eq
  change _ = (- (physicalTorusUVIntegratedDiagonal G O 0 u *
    witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum G.twist (G.grid u).2⁻¹))) ^ n at hr
  have hjet : physicalTorusUVJetFactor G S O 0 u - 1 =
      physicalTorusUVIntegratedDiagonal G O 0 u *
        witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum G.twist (G.grid u).2⁻¹) := by
    simp only [physicalTorusUVJetFactor, P, add_sub_cancel_left]
  rw [← hjet, ← show a = -(physicalTorusUVJetFactor G S O 0 u - 1) from rfl] at hr
  rw [hr]
  exact eq_sub_iff_add_eq.mp hs

end TiltedIsing.Impl.RG.Packet3
