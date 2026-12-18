-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellHaar
import TiltedIsing.Impl.RG.InfraredTorusSpectralCounting

/-! # Reindexing the complete shifted grid for quadrature -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- Signed quotient Fourier characters enumerate the reciprocal grid without
multiplicity, in the physical mode coordinates of §5.5.2 [`sec:finite-volume-sources`]. -/
@[expose] noncomputable def lastModeReciprocalGridEquiv (T : RGTorusShape) (y : Fin 3 → ℂ) :
    AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ ≃
      ↥(rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)) := by
  let k (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :=
    torusFirstStepActualModeMomentum y η
  refine Equiv.ofBijective
    (fun η => ⟨rgFourierProjection (k η), torusFirstStepActualModeMomentum_mem_rgKasteleynGrid T y η⟩)
    ⟨?_, ?_⟩
  · intro η μ he
    have h := congrArg Subtype.val he
    have arg_mem (z : ℂ) : z.arg ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨Complex.neg_pi_lt_arg z, by linarith [Complex.arg_le_pi z]⟩
    have left (η) : (k η).1 ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      simpa only [k, torusFirstStepActualModeMomentum, infraredCharacterMomentum, Prod.fst_neg,
        neg_neg] using arg_mem (infraredShiftedCharacter (torusFirstStepModePeriodLattice T)
          (torusFirstStepOrientationCharacter y) η (1, 0))
    have right (η) : (k η).2 ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      simpa only [k, torusFirstStepActualModeMomentum, infraredCharacterMomentum, Prod.snd_neg,
        neg_neg] using arg_mem (infraredShiftedCharacter (torusFirstStepModePeriodLattice T)
          (torusFirstStepOrientationCharacter y) η (0, 1))
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    have hk : k η = k μ := Prod.ext
      ((AddCircle.coe_eq_coe_iff_of_mem_Ioc (left η) (left μ)).mp (congrArg Prod.fst h))
      ((AddCircle.coe_eq_coe_iff_of_mem_Ioc (right η) (right μ)).mp (congrArg Prod.snd h))
    exact infraredShiftedCharacter_momentum_injective (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y) (torusFirstStepOrientationCharacter_norm y)
      (neg_injective hk)
  · intro q
    obtain ⟨η, hη⟩ := witnessLastMode_exists_actualCharacter T y q.val q.property
    exact ⟨η, Subtype.ext hη⟩

/-- Reindex the full two-flavour sum by the reciprocal cells used for
quadrature (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). Adding back the Fermi centre yields the
physical momentum in each flavour. -/
theorem lastMode_flavourGrid_sum_eq_reciprocalGrid
    (T : RGTorusShape) (y : Fin 3 → ℂ) (p : Fin 2 → ℝ × ℝ)
    (f : Fin 2 → FourierTorus → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    (∑ a : FiniteVolumeBBFGrid Γ,
      f a.1 (rgFourierProjection (p a.1 + finiteVolumeBBFGridMomentum Γ τ a))) =
      ∑ ν : Fin 2, ∑ k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y),
        f ν k := by
  classical
  intro Γ τ
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ν _
  let e := (Equiv.inv (AddChar (HexCoord ⧸ Γ) ℂ)).trans (lastModeReciprocalGridEquiv T y)
  have he (η : AddChar (HexCoord ⧸ Γ) ℂ) :
      rgFourierProjection (p ν + finiteVolumeBBFGridMomentum Γ τ (ν, η)) = (e η).val := by
    change _ = rgFourierProjection (torusFirstStepActualModeMomentum y η⁻¹)
    have h := witnessLastMode_flavourMomentum_eq_actual T y p ν η⁻¹
    change rgFourierProjection (p ν + finiteVolumeBBFGridMomentum Γ τ (ν, (η⁻¹)⁻¹)) =
      rgFourierProjection (torusFirstStepActualModeMomentum y η⁻¹) at h
    rwa [inv_inv] at h
  simp_rw [he]
  exact (Equiv.sum_comp e (fun k => f ν k.val)).trans (Finset.sum_attach _ (f ν))

/-- The displacement representative in the same half-open Brillouin square
as the shifted flavour covariance. -/
@[expose] noncomputable def lastModeCenteredMomentum (k : FourierTorus) : ℝ × ℝ :=
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  ((AddCircle.equivIco (2 * Real.pi) (-Real.pi) k.1).val,
   (AddCircle.equivIco (2 * Real.pi) (-Real.pi) k.2).val)

/-- The complete sum of the actual shell functions, including the quadratic
logarithm, is a sum over the reciprocal cells with the corresponding
centered displacement. Both sides use the same convention at the boundary
of the Brillouin square (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_flavourGrid_sum_eq_centeredReciprocalGrid
    (T : RGTorusShape) (y : Fin 3 → ℂ) (p : Fin 2 → ℝ × ℝ)
    (f : Fin 2 → (ℝ × ℝ) → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    (∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) =
      ∑ ν : Fin 2, ∑ k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y),
        f ν (lastModeCenteredMomentum (k - rgFourierProjection (p ν))) := by
  classical
  intro Γ τ
  refine Eq.trans ?_ (lastMode_flavourGrid_sum_eq_reciprocalGrid T y p
    (fun ν k => f ν (lastModeCenteredMomentum (k - rgFourierProjection (p ν)))))
  apply Finset.sum_congr rfl
  intro a _
  let q := finiteVolumeBBFGridMomentum Γ τ a
  have hproj : rgFourierProjection (p a.1 + q) - rgFourierProjection (p a.1) =
      rgFourierProjection q := by
    have h : rgFourierProjection (p a.1 + q) =
        rgFourierProjection (p a.1) + rgFourierProjection q := by
      apply Prod.ext <;> simp [rgFourierProjection]
    rw [h, add_sub_cancel_left]
  change f a.1 q = f a.1 (lastModeCenteredMomentum
    (rgFourierProjection (p a.1 + q) - rgFourierProjection (p a.1)))
  rw [hproj]
  congr 1
  have harg (z : ℂ) : -z.arg ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    ⟨by linarith [Complex.arg_le_pi z], by linarith [Complex.neg_pi_lt_arg z]⟩
  let α := infraredShiftedCharacter Γ (τ a.1) a.2
  have hq₁ : q.1 ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := harg (α (1, 0))
  have hq₂ : q.2 ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := harg (α (0, 1))
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact Prod.ext (AddCircle.equivIco_coe_of_mem hq₁).symm (AddCircle.equivIco_coe_of_mem hq₂).symm

end TiltedIsing.Impl.Transfer
