-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceStopBerezin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticAssembly
import Mathlib.Tactic

/-! # The native terminal Berezin Jacobian and signed kinetic product -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

/-- On the actual native history, the incoming slow readout equals the
ordered stopped Berezin integral times the unselected kinetic product
and the retained Jacobian `(Z_J/N)^2`. The first factor of the kinetic
product comes from shell one and the last comes from the terminal
subtraction at shell `J`. See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem physicalT3_nativeSlowBerezin_eq_stopped_of_geometry
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (h : PhysicalT3ReferenceHistory A V u)
    (hGeo : PhysicalT3TerminalGeometry G A u selected J lo hi)
    (UV : Algebra G.modes) :
    let z k := KernelChart.z (u k).1
    let Z := criticalComplexCumulativeNormalization z
    let q := physicalT3NativeMomentum G A
    let L i := linearDispersion A.shell (G.grid i).1 (q i)
    let R i := localDispersion A.shell (G.grid i).1 (q i) - L i
    let χ j i := nativeAdaptedInfraredCutoff A j (q i)
    (∀ j ≤ J, ‖z j‖ ≤ 1 / 4) →
    (∀ j ≤ J, ∀ i, i ∉ Finset.univ.image selected → χ j i ≠ 0 →
      L i + R i / Z (j-1) ≠ 0 ∧ (1 + z j * (χ j i : ℂ)) * L i + R i / Z (j-1) ≠ 0) →
    (∀ j < J, ∀ i, i ∉ Finset.univ.image selected → χ (j+1) i ≠ 0 →
      L i ≠ 0 ∧ ‖R i / (Z j * L i)‖ ≤ 1 / 2) →
    let kept := ∑ j ∈ Finset.range J, ∑ i ∈ Finset.univ \ Finset.univ.image selected,
      physicalT3NativeGridKineticLog G A z Z j i
    physicalT3NativeSlowBerezin G A u selected UV 0 =
      (Z J / (T.scale : ℂ))^2 * Complex.exp kept *
        berezin 2 (physicalT3NativeStoppedPolynomial G A u J selected UV) := by
  classical
  intro z Z q L R χ hz hden hsmall kept
  have hζ (j : ℕ) (hj : j ≤ J) : 1 + z j ≠ 0 :=
    norm_pos_iff.mp (by linarith [norm_one_add_ge (x := z j), hz j hj])
  have hz₀ : z 0 = 0 := h.scalar_prefix.1
  let F := physicalT3NativeSlowKineticFactor G A z selected
  have hF₀ : F 0 = 1 := by
    unfold F physicalT3NativeSlowKineticFactor
    apply Finset.prod_eq_one
    intro i hi
    obtain ⟨_, hi⟩ := Finset.mem_sdiff.mp hi
    change (if χ 0 i = 0 then 1 else
      ((1 + z 0 * (χ 0 i : ℂ)) * L i + R i / Z (0-1)) / (L i + R i / Z (0-1))) = 1
    by_cases hc : χ 0 i = 0
    · exact ite_eq_left hc
    · rw [ite_eq_right hc, hz₀, zero_mul, add_zero, one_mul,
        div_self (hden 0 (Nat.zero_le _) i hi hc).1]
  have hNorm (k : ℕ) : (∏ j ∈ Finset.range (k+1), (1+z j)) = Z k := by
    induction k with
    | zero => simp [hz₀, Z, criticalComplexCumulativeNormalization]
    | succ k ih => rw [Finset.prod_range_succ, ih]; rfl
  have hKinetic (k : ℕ) :
      (∏ j ∈ Finset.range (k+1), F j) = ∏ j ∈ Finset.range k, F (j+1) := by
    induction k with
    | zero => simpa using hF₀
    | succ k ih =>
      calc
        _ = (∏ j ∈ Finset.range (k+1), F j) * F (k+1) := Finset.prod_range_succ F (k+1)
        _ = _ := by rw [ih]; exact (Finset.prod_range_succ (fun j => F (j+1)) k).symm
  have hExp : Complex.exp kept = ∏ j ∈ Finset.range J, F (j+1) := by
    have he := physicalT3_nativeKineticProduct_of_regular G A z Z J selected
      (fun j hj => hz (j+1) hj)
      (fun j hj i hi => hsmall j hj i (Finset.mem_sdiff.mp hi).2)
    change Complex.exp kept = _ at he
    rw [he]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold F physicalT3NativeSlowKineticFactor
    rfl
  have hPrefix := physicalT3_nativeSlowBerezin_prefix_of_geometry G h hGeo UV
    (fun j hj => hζ j hj.le) (fun j hj => hden j hj.le) J le_rfl
  have hStop := physicalT3_nativeSlowBerezin_stop_of_geometry G h hGeo UV (hζ J le_rfl) (hden J le_rfl)
  rw [hPrefix, hStop]
  have hAll :
      (∏ j ∈ Finset.range J, (1 + z j)^2 * F j) * ((1 + z J)^2 * F J) =
        (Z J)^2 * Complex.exp kept := by
    rw [← Finset.prod_range_succ, Finset.prod_mul_distrib, Finset.prod_pow,
      hNorm, hKinetic, ← hExp]
  have hFactor :
      (∏ j ∈ Finset.range J, (1 + z j)^2 * F j) *
          (((1 + z J) / (T.scale : ℂ))^2 * F J) =
        (Z J / (T.scale : ℂ))^2 * Complex.exp kept := by
    simp only [div_eq_mul_inv]
    calc
      _ = ((∏ j ∈ Finset.range J, (1 + z j)^2 * F j) * ((1 + z J)^2 * F J)) *
          (((T.scale : ℂ)^2)⁻¹) := by ring
      _ = _ := by rw [hAll]; ring
  simpa only [mul_assoc] using congrArg (· *
    berezin 2 (physicalT3NativeStoppedPolynomial G A u J selected UV)) hFactor

end

end TiltedIsing.Impl.RG.Packet3
