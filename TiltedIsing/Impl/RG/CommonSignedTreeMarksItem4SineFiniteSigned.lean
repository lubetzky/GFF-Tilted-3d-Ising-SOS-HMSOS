-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchPropagation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFreshCovarianceSum
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineAddressContraction

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Addresses
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # Signed sine covariance regrouping from finite old-unit mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private theorem item4SineComponent_finiteAt_of_oldUnitMass
    (D : KernelChart) {k : ℕ} (H : Hist (k + 1)) (R : KernelRoots D.p)
    (Q : JetKernelTreeNormParameters)
    (hU : (∑' i, ((D.oldUnitRootInput H (R.insert (D.oldLocal H))).term i).normAt Q.κ Q.ρ Q.s) < ⊤)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (a : sineAddressComponents i) :
    (D.sineInputComponent H R i a).FiniteAt Q.κ Q.ρ Q.s := by
  let c := (H (Fin.last (k + 1))).1
  let z := KernelChart.z H
  have hSlope (wa : Fin 2 × Fin 2) (v : ℂ) :
      ((sineSlope D.p wa.1 wa.2).smul v).FiniteAt Q.κ Q.ρ Q.s := by
    unfold JetKernel.FiniteAt
    rw [JetKernel.smul_normAt]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sineSlope_finiteAt D.p wa.1 wa.2 Q.κ Q.ρ Q.s)
  rcases i with _ | _ | _ | i
  · change (jetLocalQuartic D.p ((1 + z) ^ 2 * c.2.2)).FiniteAt Q.κ Q.ρ Q.s
    exact (jetLocalQuartic_normAt_le D.p _ Q.κ Q.ρ Q.s Q.scale_pos).trans_lt ENNReal.ofReal_lt_top
  · exact hSlope _ _
  · rcases a with w | wa
    · change (jetLocalQuadratic D.p w JetMultiIndex.zero
        ((infraredScale D.shell (k + 1) : ℂ) * c.1 w)).FiniteAt Q.κ Q.ρ Q.s
      exact (jetLocalQuadratic_normAt_le D.p _ _ _ Q.κ Q.ρ Q.s Q.scale_pos).trans_lt ENNReal.ofReal_lt_top
    · exact hSlope _ _
  · let t : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix := .inr (.inr (.inr i))
    let U := D.oldUnitRootInput H (R.insert (D.oldLocal H))
    let N (w : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) := (U.term w).normAt Q.κ Q.ρ Q.s
    change N t < ⊤
    exact (ENNReal.le_tsum (f := N) t).trans_lt hU

/-- The sine branching covariance derivative at an independent old-unit
pairing. Summing the signed displacement components restores each
ordinary child before the ordered child tuple is collapsed. Finite old-unit
input mass provides finiteness of each remainder child and the finitely
supported local components provide their own finiteness. -/
theorem KernelChart.item4_sineBranch_hasSum_of_finiteOldUnitMass
    (D : KernelChart) (hD : D.loc = .sine) {k : ℕ}
    (H : Hist (k + 1)) (R : KernelRoots D.p)
    {g dg : JetKernelOneStepPairingData D.p} (Q : JetKernelTreeNormParameters)
    {c₁ cΓ d : ℝ} (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ))
    (hd : 0 < d)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :
    let ζ := 1 + KernelChart.z H
    let U := D.oldUnitRootInput H (R.insert (D.oldLocal H))
    let F (w : FreshBranchMarkIndex R.Ix) :=
      (wickMarkedRoot g dg Q.s ζ w.1.2.1.family w.1.2.1.mask
        (fun i => D.sineInputComponent H R (w.1.2.2 i) (w.2.1 i)) w.2.2).value (n + 2) α x
    (∑' i, (U.term i).normAt Q.κ Q.ρ Q.s) < ⊤ →
    Summable F →
    HasSum (fun a : (r : ℕ) × JetKernelOneStepColorDatum (r + 2) =>
      ζ⁻¹ ^ ((n + 2) / 2) * signedCovarianceDatumCoefficient a.2 g dg Q.s cΓ
        (fun _ => JetKernel.tsum U.term) (n + 2) α x) (∑' w, F w) := by
  classical
  intro ζ U F hU hF
  let A := (r : ℕ) × JetKernelOneStepColorDatum (r + 2)
  let J := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
  let I (a : A) := Fin (a.1 + 2) → J
  let M (a : A) (u : I a) :=
    ((i : Fin (a.1 + 2)) → sineAddressComponents (u i)) × WickMarkedRootIndex a.2.family
  let e : ((a : A) × (u : I a) × M a u) ≃ FreshBranchMarkIndex R.Ix :=
    ⟨fun w => ⟨⟨w.1.1, w.1.2, w.2.1⟩, w.2.2.1, w.2.2.2⟩,
      fun w => ⟨⟨w.1.1, w.1.2.1⟩, w.1.2.2, w.2.1, w.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let c := ζ⁻¹ ^ ((n + 2) / 2)
  let C (a : A) (u : I a) := c * signedCovarianceDatumCoefficient a.2 g dg Q.s cΓ
    (fun i => U.term (u i)) (n + 2) α x
  rw [← e.tsum_eq F]
  refine regroupCovarianceAddresses_of_summable (fun a u w => F (e ⟨a, u, w⟩)) C _
    (hF.comp_injective e.injective) (fun a u => ?_) (fun a => ?_)
  · let K (i : Fin (a.1 + 2)) := D.sineInputComponent H R (u i)
    have hK (i : Fin (a.1 + 2)) (v : sineAddressComponents (u i)) :
        (K i v).FiniteAt Q.κ Q.ρ Q.s :=
      item4SineComponent_finiteAt_of_oldUnitMass D H R Q hU (u i) v
    have hMass (i : Fin (a.1 + 2)) : (∑' v, (K i v).normAt Q.κ Q.ρ Q.s) < ⊤ := by
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.mpr (fun v _ => hK i v)
    have hCollapse (i : Fin (a.1 + 2)) : JetKernel.tsum (K i) = U.term (u i) := by
      apply JetKernel.ext_value
      funext m l y
      have h := ((D.oldUnitSineInput_value_eq_sum hD H R m l y).2 (u i)).symm
      rw [jetKernelTree_tsum_value, tsum_fintype]
      exact h
    have hTuples := (signedCovarianceDatumCoefficient_tsum_children_of_finiteMass a.2
      g dg Q c₁ cΓ d S T hd (fun i => sineAddressComponents (u i)) K hMass n α x).2
    have hprod := ((hF.comp_injective e.injective).sigma_factor a |>.sigma_factor u).tsum_prod
    refine hprod.trans ?_
    let Fv (v : (i : Fin (a.1 + 2)) → sineAddressComponents (u i)) :=
      ∑' w : WickMarkedRootIndex a.2.family,
        (wickMarkedRoot g dg Q.s ζ a.2.family a.2.mask (fun i => K i (v i)) w).value (n + 2) α x
    change (∑' v, Fv v) = C a u
    have hv (v : (i : Fin (a.1 + 2)) → sineAddressComponents (u i)) :
        Fv v = c * signedCovarianceDatumCoefficient a.2 g dg Q.s cΓ
          (fun i => K i (v i)) (n + 2) α x :=
      wickMarkedRoot_sum_eq_signedCovarianceDatumCoefficient a.2 S T hd Q.rho_pos ζ
        (fun i => K i (v i)) (fun i => hK i (v i)) (n + 2) α x
    simp only [hv, C, tsum_mul_left, hTuples, hCollapse]
  · have h := (signedCovarianceDatumCoefficient_tsum_children_of_finiteMass a.2
      g dg Q c₁ cΓ d S T hd (fun _ => J) (fun _ i => U.term i) (fun _ => hU) n α x).2
    simp only [C, tsum_mul_left]
    exact congrArg (c * ·) h

end TiltedIsing.Impl.RG.Packet3
