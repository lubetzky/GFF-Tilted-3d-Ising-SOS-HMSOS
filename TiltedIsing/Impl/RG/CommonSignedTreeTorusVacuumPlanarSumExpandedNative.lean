-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumNativeJointMass
import Mathlib.Tactic

/-! # Joint native vacuum mass from the expanded relative root budgets -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51

/-- On the same native scale and radius, the expanded relative root
series supply all three sectors and the pointwise correction root
bounds. The remaining numerical reserve is the ordinary sector mass
used by the native connected tree sum. -/
theorem vacuumPlanar_expandedCorrection_nativeMass_of_relativeRoots
    {p : Fin 2 → ℝ × ℝ} (gc g : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    {κ ρ s Cint Cgram Cpoint H lo x : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo)
    (G : JetKernelTreeShellControl g κ s Cint Cgram)
    (hpoint : ∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2 - b.2) ≤
      Cpoint * s ^ (1 + (a.1.2.order + b.1.2.order)))
    (hp : 0 ≤ Cpoint) (hρ : 0 < ρ) (hρg : 8 * Real.sqrt Cgram ≤ ρ)
    (hsmall : 2 * max (Cpoint/Cgram) (Cint/Cgram) * x < 1)
    (T : RGTorusShape) (hshape : rgTorusShapeNorm T ≤ H)
    (hsize : lo ≤ (T.scale : ℝ) * s) (e : CoefficientRgEdge)
    (hE : ∀ t u n α z, ‖E (u.map (fun a => (a.1 + selectedPatchFourierCoord t,a.2))) n α
      (fun i => z i+t)‖ = ‖E u n α z‖)
    (hRoots : ∀ {m : ℕ}, m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (fun u : (Σ n, CorrectionPositiveWord n m) × OrderedFieldRoot =>
        vacuumPlanarCorrectionSectorRoot gc E typ κ ρ s u.1 u.2))
    (hOrd : (∑' u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot,
      vacuumPlanarCorrectionSectorRoot gc E (fun j => j.elim0) κ ρ s u.1 u.2) < x) :
    let B := vacuumPlanarCorrectedCoefficientEnvelope gc E
    let Γ := torusFirstStepModePeriodLattice T
    let word (γ : Γ) : SourceWord := [e,(repeatedSourceImageEquiv Γ e γ).val]
    (∀ u, u.length ≤ 2 → ∀ n α z, Summable (vacuumPlanarCorrectionRootEnvelope gc E u (n+2) α z)) ∧
    Summable (fun j : Γ × BulkVacuumRowIndex 2 => ‖bulkVacuumBBFRow g B (word j.1) j.2‖) := by
  intro B Γ word
  have hRows {m : ℕ} (hm : m ≤ 2) (typ : Fin m → Fin 3) :=
    vacuumPlanar_correctionSector_summable_of_expandedRoots gc E typ κ hρ.le G.scale_pos
      (hRoots hm typ)
  refine ⟨?_, ?_⟩
  · intro u hu n α z
    exact vacuumPlanar_correctionRoots_summable_of_relativeSectorMass gc E κ hρ G.scale_pos hE
      u n α z (hRoots hu (fun j => (u.get j).2))
  · apply vacuumPlanar_expandedCorrection_joint_summable_of_sectorMass gc g E hκ hH hlo G
      hpoint hp hρ hρg hsmall T hshape hsize e
    · intro u t n α z
      exact congrArg norm (vacuumPlanarCorrectedCoefficientEnvelope_translate_of_input gc E t
        (fun a => (a.1 + selectedPatchFourierCoord t,a.2)) (hE t) u n α z)
    · intro m hm typ
      exact (hRows hm typ).1
    · exact (hRows (m := 0) (by decide) (fun j => j.elim0)).2.trans_lt hOrd

end TiltedIsing.Impl.RG.Packet3

