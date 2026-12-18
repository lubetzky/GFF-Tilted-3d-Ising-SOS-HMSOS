-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import TiltedIsing.Impl.RG.JetKernelConcreteMultilinear
import Mathlib.Tactic

/-! # The sector-one calibration clause is algebraic

`Packet7W4SectorOneCalibration` is `markedUVDepthOneCalibration` at `w = 1` for all `g` of the
disc.  Its content is the homogeneity of `markedFlow` at depth one in the initial kernel (the
canonical integration is homogeneous in the marked slot) and of the calibrated antiperiodization
in the kernel.  The identity holds for every `L`, hence eventually. -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- Normalization commutes with scalar multiples. -/
theorem packet7W4_normalize_smul {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (ζ c : ℂ) :
    (K.smul c).normalize ζ = (K.normalize ζ).smul c := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.smul, JetKernel.normalize]
  ring

/-- Scalar multiples commute with the sum of two kernels. -/
theorem packet7W4_add_smul {p : Fin 2 → ℝ × ℝ} (K L : JetKernel p) (c : ℂ) :
    (K.smul c).add (L.smul c) = (K.add L).smul c := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.smul, JetKernel.add]
  ring

/-- Scalar multiples commute with `JetKernel.tsum`. -/
theorem packet7W4_tsum_smul {I : Type*} {p : Fin 2 → ℝ × ℝ} (F : I → JetKernel p) (c : ℂ) :
    JetKernel.tsum (fun i => (F i).smul c) = (JetKernel.tsum F).smul c := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.tsum, JetKernel.smul]
  rw [tsum_mul_left]

/-- Two scalar multiples commute. -/
theorem packet7W4_smul_comm {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (c d : ℂ) :
    (K.smul c).smul d = (K.smul d).smul c := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.smul]
  ring

/-- The canonical integration is homogeneous in its contracted one-input slot. -/
theorem packet7W4_canonicalSelf_smul {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (h : ℕ) (a : (jetKernelCanonicalIntegration g).selfDatum h) (X : JetKernel p) (c : ℂ) :
    (jetKernelCanonicalIntegration g).self h a (X.smul c) =
      ((jetKernelCanonicalIntegration g).self h a X).smul c := by
  have h1 := JetKernel.oneStepColorContraction_update_smul (g h) (r := 1) a.datum (fun _ => X) 0 c X
  have e1 : (fun _ : Fin 1 => X.smul c) = Function.update (fun _ => X) 0 (X.smul c) := by
    funext i
    rw [Subsingleton.elim i 0]
    simp
  have e2 : (fun _ : Fin 1 => X) = Function.update (fun _ => X) 0 X := by
    funext i
    rw [Subsingleton.elim i 0]
    simp
  change JetKernel.oneStepColorContraction (g h) 1 a.datum (fun _ => X.smul c) =
    (JetKernel.oneStepColorContraction (g h) 1 a.datum (fun _ => X)).smul c
  rw [e1, e2]
  exact h1

/-- The canonical integration is homogeneous in one slot of its branching operators. -/
theorem packet7W4_canonicalBranching_smul {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (h r : ℕ) (a : (jetKernelCanonicalIntegration g).branchingDatum h r) (V X : JetKernel p)
    (i : Fin r) (c : ℂ) :
    (jetKernelCanonicalIntegration g).branching h r a
        (fun v => if v = i then X.smul c else V) =
      ((jetKernelCanonicalIntegration g).branching h r a
        (fun v => if v = i then X else V)).smul c := by
  have h1 := JetKernel.oneStepColorContraction_update_smul (g h) (r := r) a (fun _ => V) i c X
  have e : ∀ Y : JetKernel p, (fun v : Fin r => if v = i then Y else V) =
      Function.update (fun _ => V) i Y := by
    intro Y
    funext v
    by_cases hv : v = i
    · subst hv; simp
    · simp [hv]
  change JetKernel.oneStepColorContraction (g h) r a (fun v => if v = i then X.smul c else V) =
    (JetKernel.oneStepColorContraction (g h) r a (fun v => if v = i then X else V)).smul c
  rw [e, e]
  exact h1

/-- The marked terms of the canonical integration are homogeneous in the marked input. -/
theorem packet7W4_markedTerm_smul {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (k : ℕ) (V J : JetKernel p) (c : ℂ) (i : MarkIx (jetKernelCanonicalIntegration g) k) :
    markedTerm (jetKernelCanonicalIntegration g) k V (J.smul c) i =
      (markedTerm (jetKernelCanonicalIntegration g) k V J i).smul c := by
  rcases i with a | ⟨t, a, i⟩
  · exact packet7W4_canonicalSelf_smul g k a J c
  · change ((jetKernelCanonicalIntegration g).branching k (t + 2) a
        (fun v => if v = i then J.smul c else V)).smul ((Nat.factorial (t + 2) : ℂ)⁻¹) = _
    rw [packet7W4_canonicalBranching_smul]
    exact packet7W4_smul_comm _ _ _

/-- At depth one the marked flow is homogeneous in the initial kernel. -/
theorem packet7W4_markedFlow_one_smul (G : AdaptedInfraredCutoffData)
    (ν : ℂ → OrdinaryEndpoint) (S S₀ : ℂ → ℤˣ → JetKernel G.shell.p) (g : ℂ) (w : ℤˣ) (c : ℂ)
    (hS : S g w = (S₀ g w).smul c) :
    markedFlow G ν S g w 1 = (markedFlow G ν S₀ g w 1).smul c := by
  change ((S g w).normalize (nativeDivisor G g 0)).add
      (JetKernel.tsum (markedTerm _ 0 (bulk G ν g 0)
        ((S g w).normalize (nativeDivisor G g 0)))) = _
  rw [hS, packet7W4_normalize_smul]
  change _ = (((S₀ g w).normalize (nativeDivisor G g 0)).add
      (JetKernel.tsum (markedTerm _ 0 (bulk G ν g 0) ((S₀ g w).normalize (nativeDivisor G g 0))))).smul c
  rw [← packet7W4_add_smul, ← packet7W4_tsum_smul]
  congr 2
  funext i
  exact packet7W4_markedTerm_smul _ 0 _ _ c i

/-- The calibrated antiperiodization is homogeneous in the kernel. -/
theorem packet7W4_calibratedAntiperiodization_smul (G : AdaptedInfraredCutoffData) (L : ℝ)
    (K : JetKernel G.shell.p) (c : ℂ) :
    packet7C3CalibratedAntiperiodization G L (K.smul c) =
      c • packet7C3CalibratedAntiperiodization G L K := by
  unfold packet7C3CalibratedAntiperiodization packet7C3ModeSymbolPolynomial
  have hs : (K.smul c).symbol = fun n α q => c * K.symbol n α q := by
    funext n α q
    exact JetKernel.symbol_smul K c n α q
  rw [hs, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [smul_smul]
    congr 1
    ring
  · simp

/-- **The depth-one calibration identity**, for all `L` (clause `markedUVDepthOneCalibration`). -/
theorem packet7W4_markedUVDepthOneCalibration (G : AdaptedInfraredCutoffData)
    (ν : ℂ → OrdinaryEndpoint) (g : ℂ) (w : ℤˣ) (L : ℝ) :
    markedUVDepthOneCalibration G ν g w L := by
  have hflow : markedFlow G ν (packet7C3SelectedMarkedUVEndpoint G) g w 1 =
      (markedFlow G ν (markedUVRaw G) g w 1).smul (packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ :=
    packet7W4_markedFlow_one_smul G ν _ _ g w _ rfl
  unfold markedUVDepthOneCalibration targetS
  rw [hflow, packet7W4_calibratedAntiperiodization_smul, if_neg (by decide), smul_sub, smul_smul,
    packet7C3ComplexDensity, div_eq_inv_mul]

/-- **`Packet7W4SectorOneCalibration` holds for every chart and every radius.** -/
theorem packet7W4_sectorOneCalibration {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε : ℝ) :
    Packet7W4SectorOneCalibration P i R ε := fun g _ =>
  Eventually.of_forall fun L =>
    packet7W4_markedUVDepthOneCalibration (packet7C3SelectedChart P i)
      (fun z => selectedOrdinaryUVEndpoint P i z) g.1 1 L

end TiltedIsing.Impl.Reference.Packet7R1
