-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetOuterLift

/-! # Derivative-labelled coefficients of physical outgoing rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The derivative-labelled coefficient from a physical spatial output.
The spatial lift and the signed dual act before quotient jet absorption. -/
@[expose] noncomputable def uvFieldNativeSection_outerReceive
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m d : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ)
    (rB rW : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : GeneratorSpace d) (l : JetLeg × Q[T]) : ℂ :=
  ∑ j, let b := (out j).2
    let x := torusFirstStepModeQuotientEquiv T (out j).1
    (v j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW b) *
      ∑ w : Fin 2, uvFieldNativeSection_receive ix C J
        ((if b then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero), x) l

/-- The coefficients of the actual signed spatial lift reassemble its
absorbed section vector, keeping every derivative label before emission. -/
theorem uvFieldNativeSection_absorbedOuterLift_eq_receive
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m d : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (P : PhysicalDispersionSetup)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hA : (1 + (uvFieldNativeSectionCompensator P ix).transpose * C).det ≠ 0)
    (rB rW : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : GeneratorSpace d) :
    let J := uvFieldNativeSectionCompensator P ix
    let RB := (1 + C * J.transpose)⁻¹
    let RW := (1 + J.transpose * C).transpose⁻¹
    let R := firstStepGaussianLinearGeneratorMap (fun i j => RB i j) (fun i j => RW i j)
    R (uvFieldNativeSection_outerLift G ix rB rW out v) =
      ∑ l, uvFieldNativeSection_outerReceive G ix C J rB rW out v l •
        uvFieldNativeSectionVector ix l := by
  intro J RB RW R
  let basis := Pi.basisFun ℂ (Fin (2*d))
  let L := uvFieldNativeSection_outerLift G ix rB rW out
  have hBasis : (∑ j, v j • basis j) = v := by
    simpa only [basis, Pi.basisFun_repr] using basis.sum_repr v
  have hL (j : Fin (2*d)) : L (basis j) =
      physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2 •
        ∑ w : Fin 2, uvFieldNativeSectionVector ix
          ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T (out j).1) := by
    simp only [L, basis, uvFieldNativeSection_outerLift, Module.Basis.constr_basis]
  have hR (u : JetLeg × Q[T]) : R (uvFieldNativeSectionVector ix u) =
      ∑ l, uvFieldNativeSection_receive ix C J u l • uvFieldNativeSectionVector ix l :=
    uvFieldNativeSection_absorbedVector_eq_receivingSum ix P C hA u
  change R (L v) = _
  let coeff (j : Fin (2*d)) := v j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2
  let u (j : Fin (2*d)) (w : Fin 2) : JetLeg × Q[T] :=
    ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
      torusFirstStepModeQuotientEquiv T (out j).1)
  let term j w l := (coeff j * uvFieldNativeSection_receive ix C J (u j w) l) •
    uvFieldNativeSectionVector ix l
  calc
    R (L v) = ∑ j, ∑ w, ∑ l, term j w l := by
      conv_lhs => rw [← hBasis]
      simp only [map_sum, map_smul, hL, hR, Finset.smul_sum, smul_smul, term, coeff, u, mul_assoc]
    _ = ∑ j : Fin (2*d), ∑ l, ∑ w, term j w l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ l, ∑ j : Fin (2*d), ∑ w, term j w l := Finset.sum_comm
    _ = _ := by
      simp only [uvFieldNativeSection_outerReceive, coeff, u, term, Finset.mul_sum, Finset.sum_smul]

end TiltedIsing.Impl.RG.Packet3
