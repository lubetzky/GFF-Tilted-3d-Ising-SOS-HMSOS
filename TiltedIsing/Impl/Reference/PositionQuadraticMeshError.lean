-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshTrim
public import TiltedIsing.Impl.Reference.PositionQuadraticMeshTrimContact
import TiltedIsing.Impl.Reference.PositionKineticBranchSum
import Mathlib.Tactic

/-! # The diagonal quadratic mesh error of one retained row -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- The mass and both slope meshes differ from the corresponding signed
raw contact by an inverse-period error in the pretrim mass. -/
theorem nativePositionQuadraticContact_meshError_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (κ ρ r : ℝ) (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (r/2)*((packet7InitialRadius D/2)*L))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*L) ≤ r/2/2)
    (hPeriod : Real.pi ≤ L) (w : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n, hn⟩, w) ∈
          lowShellModes (packet7InitialRadius D) L j)
    {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (trim : NativePositionTrim f 0 dirs)
    (row : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure row.variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
    let lab : NativePositionLocalLabel 0 :=
      .inl (nativePositionLocalPairColors (decide (w = 1)), axis.map fun i => (1,i))
    let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
      else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
    let M := ordinaryJetMass T κ ρ (r/2) r dirs row
    M < ⊤ →
    ‖nativePositionQuadraticMeshRead c L w axis (nativeSuccessorPairedJetWord c L T a β dirs row) -
      J * nativePositionContactAmplitude (m := 0) trim (nativePositionTrimGeometryT T r hr)
        β 1 row lab‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T*(r/2)*ρ^2))) *
        (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * M := by
  intro c T Q a lab J M hM
  by_cases hf : f = 2
  · subst f
    let G := nativePositionTrimGeometryT T r hr
    have hW : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂row.variation) < ⊤ := by
      apply ENNReal.lt_top_of_mul_ne_top_right hM.ne
      apply ENNReal.ofReal_ne_zero_iff.mpr
      positivity
    have hRows (b : trim.Branch) : IsFiniteMeasure (trim.measure G row b).variation :=
      NativePositionTrim.measure_isFiniteMeasure_T trim b (by decide) T κ r hr hκ row hW
    have hTrim := trim.quadraticMesh_T c L T r κ hr hκ j w axis hMode a β row hW hRows
    have hAtoms := nativePositionContactAtomRead_quadraticMesh D hL j w axis hMode trim G β 1 row
    have ha : a = (((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ) : ℂ) :=
      (Complex.ofReal_inv _).symm
    simp only at hTrim hAtoms
    rw [← ha] at hAtoms
    rw [← nativePositionQuadraticMeshRead_lowModeProjection c L T j w axis hMode, hTrim, hAtoms]
    change ‖_ + J * _ - J * _‖ₑ ≤ _
    rw [add_sub_cancel_right]
    have H := trim.quadraticMesh_branches_le D hL j κ ρ (r/2) (half_pos hr) hκ.le hρ hFine hPeriod
      w axis hMode G β row (r/2) (half_le_self (half_pos hr).le)
    dsimp only at H
    rw [← ha] at H
    have hMass := trim.branches_mass_le_T (by decide) T κ ρ r hr hκ hρ.le row
    rw [nativeJetMass_zeroSources] at hMass
    exact H.trans ((mul_le_mul' le_rfl hMass).trans_eq (mul_assoc _ _ _).symm)
  · have hRead := nativePositionQuadraticMeshRead_pairedJetWord_eq_zero_of_degree_ne
      c L T j w axis hMode hf a β dirs row
    have hd : f ≠ nativePositionLocalWordLabels.degree 0 lab := hf
    simp [hRead, nativePositionContactAmplitude, hd]

end TiltedIsing.Impl.Reference.Packet7R1
