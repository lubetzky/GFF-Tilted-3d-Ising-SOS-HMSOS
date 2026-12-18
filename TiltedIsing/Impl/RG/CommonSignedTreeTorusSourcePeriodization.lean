-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkPeriodization
import TiltedIsing.Impl.RG.JetKernelFiniteVolumePeriodization
import Mathlib.Tactic

/-! # Source-anchored coordinates on the common torus grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped BigOperators

/-- The full position tuple occurs in a source-anchored row. In
particular the first field is periodized along with all other fields. -/
theorem GridModes.source_row_eq_periodized {n d : ℕ}
    (F : GridModes n) (a : Fin d → Fin 4 × AddChar (Pt ⧸ F.period) ℂ)
    (f : (Fin d → Pt) → ℂ) (hf : Summable (fun x => ‖f x‖)) :
    letI sites := F.sites
    let α := Prod.fst ∘ a
    let q i := finiteVolumeBBFGridMomentum F.period F.twist (infraredLabelFlavor (α i),(a i).2)
    let χ i := finiteVolumeJetChargeCharacter (α i) (q i)
    (∑' x, f x * jetSymbolPhase α q x) =
      ∑ y : Fin d → Pt ⧸ F.period,
        finiteVolumeRelativePeriodization F.period (fun i => F.legBoundaryCharacter (α i)) f y *
          ∏ i, χ i (infraredTorusImageEquiv F.period (y i, 0)) := by
  letI sites := F.sites
  intro α q χ
  have hc (i : Fin d) :
      (χ i).compAddMonoidHom F.period.subtype = F.legBoundaryCharacter (α i) := by
    exact F.legBoundaryCharacter_eq_restriction (α i) (a i).2
  have hu (i : Fin d) (x : Pt) : ‖χ i x‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  have h := finiteVolumeRelativePeriodization_pairing F.period χ hu f hf
  simp_rw [hc] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply tsum_congr
    intro x
    unfold jetSymbolPhase
    rw [Finset.mul_sum, Complex.exp_sum]
    simp only [χ, finiteVolumeJetChargeCharacter, AddChar.coe_mk, Complex.ofReal_mul]
  · apply Finset.sum_congr (Finset.ext fun x => by simp)
    intro x _
    rfl

/-- The source readout of the common finite polynomial is exactly the
projection of the absolute-position periodized rows. There is no volume
prefactor in this source-anchored evaluation, and the factorial is the
one already carried by `GridModes.source`. -/
theorem GridModes.source_eq_periodizedRows {n : ℕ}
    (F : GridModes n) (j : ℕ) (K : Raw)
    (hK : ∀ d a, Summable fun x => ‖K d a x‖) :
    letI sites := F.sites
    let M := Fin 4 × AddChar (Pt ⧸ F.period) ℂ
    let q (a : M) := finiteVolumeBBFGridMomentum F.period F.twist (infraredLabelFlavor a.1,a.2)
    let ψ (a : M) := finiteVolumeBBFGridField F.period F.index a.1 a.2
    let row d (a : Fin d → M) (m : Fin d → JetMultiIndex) :=
      ∑ y : Fin d → Pt ⧸ F.period,
        finiteVolumeRelativePeriodization F.period (fun i => F.legBoundaryCharacter (a i).1)
          (K d (fun i => ((a i).1,m i))) y *
          ∏ i, finiteVolumeJetChargeCharacter (a i).1 (q (a i))
            (infraredTorusImageEquiv F.period (y i, 0))
    F.source j K = ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow j))
      (∑ k ∈ Finset.range (2*n), ∑ a : Fin (k+2) → M,
        ((((k+2).factorial : ℂ)⁻¹ * ∑ m : Fin (k+2) → JetMultiIndex,
          row (k+2) a m * jetWordMultiplier (Prod.fst ∘ a) m (q ∘ a)) •
          ExteriorAlgebra.ιMulti ℂ (k+2) (ψ ∘ a))) := by
  letI sites := F.sites
  intro M q ψ row
  unfold GridModes.source
  apply congrArg (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow j)))
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  apply Finset.sum_congr rfl
  intro m _
  exact congrArg (· * jetWordMultiplier (Prod.fst ∘ a) m (q ∘ a))
    (F.source_row_eq_periodized a (K (k+2) (fun i => ((a i).1,m i))) (hK _ _))

end TiltedIsing.Impl.RG.Packet3

