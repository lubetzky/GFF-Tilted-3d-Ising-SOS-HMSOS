-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelTorus
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeRowEvaluation

/-! # The bulk periodized chart in the physical finite reassembly -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped BigOperators

/-- The character carried by one ordered leg of the common grid.
The black and white orientations use reciprocal boundary characters. -/
@[expose] def GridModes.legBoundaryCharacter {n : ℕ} (F : GridModes n) (a : Fin 4) :
    AddChar F.period ℂ :=
  (if a.val % 2 = 0 then (F.twist (infraredLabelFlavor a))⁻¹
    else F.twist (infraredLabelFlavor a)).compAddMonoidHom F.period.subtype

/-- The ordered Fourier test has the assigned character along the entire
period lattice, for either Grassmann orientation. -/
theorem GridModes.legBoundaryCharacter_eq_restriction {n : ℕ} (F : GridModes n)
    (a : Fin 4) (η : AddChar (Pt ⧸ F.period) ℂ) :
    (finiteVolumeJetChargeCharacter a
      (finiteVolumeBBFGridMomentum F.period F.twist (infraredLabelFlavor a,η))).compAddMonoidHom
        F.period.subtype = F.legBoundaryCharacter a := by
  letI sites := F.sites
  ext γ
  have h := finiteVolumeJetChargeCharacter_grid_period F.period
    (F.twist (infraredLabelFlavor a)) (F.unitary (infraredLabelFlavor a)) η a γ
  by_cases ha : a.val % 2 = 0 <;>
    simpa only [GridModes.legBoundaryCharacter, AddChar.compAddMonoidHom_apply,
      finiteVolumeBBFGridMomentum, AddSubgroup.subtype_apply, ha, ite_true, ite_false,
      AddChar.inv_apply'] using h

/-- Periodizing the ordered planar rows and then evaluating them on the
finite retained carrier yields exactly the normalized bulk contribution
in `GridModes.finite_reassembly`. The momentum, leg character, volume
factor, factorial and active projection are all those of the same grid. -/
theorem GridModes.bulk_eq_periodizedRows {n : ℕ}
    (F : GridModes n) (j : ℕ) {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) (hK : K.FiniteAt κ b s) :
    letI sites := F.sites
    let M := Fin 4 × AddChar (Pt ⧸ F.period) ℂ
    let q (a : M) := finiteVolumeBBFGridMomentum F.period F.twist (infraredLabelFlavor a.1,a.2)
    let ψ (a : M) := finiteVolumeBBFGridField F.period F.index a.1 a.2
    let weight k := (Fintype.card (Pt ⧸ F.period) : ℂ) / ((k+2).factorial : ℂ)
    let rows k a := K.periodizedRelativeRow F.period (k+1) a
      (fun i => F.legBoundaryCharacter (a i.succ).1)
    F.bulk j K = ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow j))
      (finiteVolumeJetRowPolynomial F.period p Prod.fst q ψ weight rows) := by
  letI sites := F.sites
  intro M q ψ weight rows
  have hchar (a : M) : (finiteVolumeJetChargeCharacter a.1 (q a)).compAddMonoidHom
      F.period.subtype = F.legBoundaryCharacter a.1 := by
    exact F.legBoundaryCharacter_eq_restriction a.1 a.2
  have hpol := K.periodizedRelativeRow_polynomial_eq F.period Prod.fst q ψ weight
    F.legBoundaryCharacter hchar hκ hb hs hK
  apply congrArg (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow j)))
  exact hpol.symm

end TiltedIsing.Impl.RG.Packet3

