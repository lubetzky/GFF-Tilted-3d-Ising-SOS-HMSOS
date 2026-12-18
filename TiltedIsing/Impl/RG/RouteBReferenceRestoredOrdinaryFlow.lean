-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedRestore
public import TiltedIsing.Impl.Reference.W1Interface
import TiltedIsing.Impl.Reference.W4OrdinarySeedCap
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Trim
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalTrialSampled

/-! # The prepared ordinary prefix of the restored reference run -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The restored run's ordinary prepared prefix is the C.3 sampled
bulk recursion at the same coupling and coefficient measures. The
outgoing normalization commutes with the Taylor trim. -/
theorem routeBRestoredInitialOrdinaryQuartic_preparedOrdinary_eq_bulk
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) :
    let D := physicalNativeShellChart A
    let ν (f : ℕ) (a : Fin f → Bool × Bool) :=
      if hf : 2 ≤ f then
        (packet7C3SeedPhysicalFactor D f : ℂ) •
          routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
    ∀ j, X.sourcePrepared j [] = (bulk D (fun _ => ν) g j).value := by
  classical
  intro D ν X hguard j
  let K := physicalKernelChart A false
  let z := nativeStepRatio D g
  let l := fun k => packet7C3Quartic D g k
  let Q : ℕ → Item4TrialQuadratic := fun _ => (0,0)
  let U := bulk D (fun _ => ν) g
  have hratio : packet7C3SelectedNativeRatios D g = z := rfl
  have hHist (k : ℕ) : X.history k = item4TrialTaylorHistory Q l z k := by
    cases k with
    | zero => rfl
    | succ k =>
      change ((0, 0, l (k+1)), z (k+1)) = _
      simp [item4TrialTaylorHistory, Q]
      exact ⟨rfl, rfl⟩
  have hPair (k : ℕ) : X.paired k = sourceRGShellPairing D (criticalComplexShells D z true k) :=
    (routeBOrientedTaylorRun_paired_eq_nativeShell A b g c V hfin k (hguard k)).1
  have hIn (k : ℕ) : K.input (X.state k).1 (X.ordinaryPrefix k) = U k := by
    induction k with
    | zero =>
      rw [K.first_input_eq_endpoint _ rfl]
      change (JetKernel.localize D.shell.p (infraredScale D.shell 0) ⟨0, 0, l 0⟩).add
        (packet7C3SampledOrdinarySeed D ν (1+z 0)) = U 0
      rw [show U 0 = bulk D (fun _ => ν) g 0 from rfl, bulk_zero_eq, hratio]
      exact congrArg (fun t => (JetKernel.localize D.shell.p (infraredScale D.shell 0)
        ⟨0,0,t⟩).add (packet7C3SampledOrdinarySeed D ν (1+z 0)))
        (packet7C3ComplexQuartic_real D 0 g).symm
    | succ k ih =>
      let T := fun l => sourceRGShellPairing D (criticalComplexShells D z true l)
      let R := (jetKernelCanonicalIntegration T).integration k (U k)
      have hR : (jetKernelCanonicalIntegration (fun _ => X.paired k)).integration k
          (K.input (X.state k).1 (X.ordinaryPrefix k)) = R := by
        rw [ih]
        exact canonicalIntegration_congr_step k (hPair k) (U k)
      have hζ : 1 + z (k+1) ≠ 0 := hguard (k+1)
      have hh (m : ℕ) : (fun i : Fin (m+1) => X.history i.val) =
          fun i => item4TrialTaylorHistory Q l z i.val := funext fun i => hHist i.val
      change K.input (fun i => X.history i.val) (K.next (fun i => X.history i.val)
        ((jetKernelCanonicalIntegration (fun _ => X.paired k)).integration k
          (K.input (X.state k).1 (X.ordinaryPrefix k)))) = U (k+1)
      rw [hR, hh (k+1), item4Trial_prepared_succ A Q l z k R hζ]
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      have hTrim : ((K.rem (k+1) R).normalize (1+z (k+1))) =
          ((R.normalize (1+z (k+1))).trim D.shell (k+1)) :=
        (physicalT2_trim_normalize R D.shell (k+1) (1+z (k+1))).symm
      rw [hTrim]
      have hLocal : (item4TrialSampledHistory Q l z).localCoefficients (k+1) =
          (packet7C3NativeOrdinaryHistory D g).localCoefficients (k+1) :=
        congrArg (fun t => (⟨0,0,t⟩ : JetLocalCoefficients))
          (packet7C3ComplexQuartic_real D (k+1) g).symm
      rw [hLocal]
      rfl
  exact congrArg JetKernel.value (hIn j)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
