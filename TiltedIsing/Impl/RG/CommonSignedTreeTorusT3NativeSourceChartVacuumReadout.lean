-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPhysicalQuotientOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartVacuumMass
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellVacuumRows

/-! # Vacuum readout on the actual prepared quotient input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

private theorem absoluteWordPolynomial_scalarPart_eq_zero
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {d : ℕ}
    (wave : JetLeg × ((ℤ × ℤ) ⧸ Γ) → GeneratorSpace d)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    grassmannScalarPart d (hmsosSampledShell_absoluteWordPolynomial Γ wave K) = 0 := by
  have hz (k : ℕ) (v : Fin (2 * (k + 1)) → GeneratorSpace d) :
      grassmannScalarPart d (ExteriorAlgebra.ιMulti ℂ (2 * (k + 1)) v) = 0 := by
    rw [grassmannScalarPart_eq_augmentation]
    change ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti ℂ (2 * (k + 1)) v) = (0 : ℂ)
    rw [ExteriorAlgebra.ιMulti_apply, map_list_prod]
    simp [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv, Nat.mul_succ]
  simp only [hmsosSampledShell_absoluteWordPolynomial, map_sum, map_smul, hz,
    smul_zero, Finset.sum_const_zero]

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- Read the scalar of the actual prepared shell from the complete grid
vacuum words of its bulk chart and its carried sourced chart. -/
theorem physicalT3PreparedStep_logOrder_scalar_eq_sourcedChartVacuum
    (k r : ℕ) (P : Algebra G.modes) (κ ρ : ℝ) (hρ : 0 < ρ) {m n : ℕ}
    (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    let s := infraredScale D.shell k
    let H := physicalT3HybridSampledShells G A u
    let wave l x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 x
    let project := ExteriorAlgebra.map (G.projection D k)
    ∀ (e : Fin m → (ℤ × ℤ) ⧸ Γ) (U : FiniteVolumeJetChart Γ) (V : SourcedJetChart Γ),
    WitnessGridChartBalanced U →
    (∀ n (a : Fin (n + 2) → JetLeg) x, ¬Even (n + 2) →
      sourcedJetChartDecode Γ e 2 κ ρ s V n a x = 0) →
    let bulk := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ s U
    project P = project (bulk + sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave V) →
    let K := ((SourcedBBFChild.sourced m e V).siteWordCoefficient (d := G.modes) τ κ ρ s) ∘
      finiteVolumeBBFAbsoluteWordEmbedding Γ G.modes
    grassmannScalarPart G.modes (H.logOrder k P (r + 1)) =
      hmsosSampledShell_gridVacuumRow Γ τ G.grid site H k κ ρ s U K r := by
  intro Γ D τ s H wave project e U V hU hEven bulk hP K
  let θ : AddChar (ℤ × ℤ) ℂ := (torusFirstStepOrientationCharacter G.twist)⁻¹
  have hθ : ∀ x, ‖θ x‖ = 1 := fun x => by simp [θ, torusFirstStepOrientationCharacter_norm]
  obtain ⟨_, hcov⟩ := physicalT3HybridCovariance_diag G A u k
  have hnest : H.active (k + 1) ⊆ H.active k :=
    coefficientRgRetainedCutoffModes_succ_subset D k _
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hkin : bilinearForm G.modes (H.kinetic k) = 0 := by
    change bilinearForm G.modes 0 = 0
    simp [bilinearForm]
  have hword := (sourcedJetChartPolynomial_eq_absoluteWord_of_even
    Γ (d := G.modes) τ e κ ρ s V hEven).2 (fun l => wave l.1 l.2)
  change hmsosSampledShell_absoluteWordPolynomial Γ (fun l => wave l.1 l.2) K =
    sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave V at hword
  have hRead := H.logOrder_eq_gridVacuum_add_words_of_activeInput
    Γ D.shell.p θ hθ G.grid site k r P hnest hcov κ ρ s hρ hs U hU K (by
      rw [hkin, add_zero]
      change project P = project (bulk +
        hmsosSampledShell_absoluteWordPolynomial Γ (fun l => wave l.1 l.2) K)
      rw [hword]
      exact hP)
  have hone : grassmannScalarPart G.modes (1 : Algebra G.modes) = 1 := by
    rw [grassmannScalarPart_eq_augmentation]
    exact map_one (ExteriorAlgebra.algebraMapInv : Algebra G.modes →ₐ[ℂ] ℂ)
  rw [hRead, map_add, absoluteWordPolynomial_scalarPart_eq_zero, add_zero, map_smul,
    hone, smul_eq_mul, mul_one]
  rfl

end TiltedIsing.Impl.RG.Packet3
