-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusContraction
public import TiltedIsing.Impl.RG.CoefficientRgSampledPhysicalIntegration
public import TiltedIsing.Impl.Grassmann.Berezin
import Mathlib.Tactic

/-! # The physical Fourier grid and its regular Berezin contraction -/

public section

open TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The period character used by the production torus enumeration. -/
@[expose] noncomputable def physicalTorusBoundary {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) : AddChar (ℤ × ℤ) ℂ :=
  (torusFirstStepOrientationCharacter G.twist)⁻¹

/-- The relative momentum of a regular mode, with its moving Fermi
point restored, is a mode of the original orientation twist. -/
theorem physicalTorusGrid_planeWave {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (i : Fin G.modes) (x : ℤ × ℤ) :
    let q := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist A) (G.grid i)
    Complex.exp (Complex.I * (momentumPairing (A.shell.p (G.grid i).1 + q) (x.1,x.2) : ℂ)) =
      (physicalTorusBoundary G x)⁻¹ * (G.grid i).2 (x : Q[T]) := by
  exact finiteVolumeBBFGrid_physical_planeWave Γ[T] A.shell.p (physicalTorusBoundary G)
    (fun x => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
    (G.grid i).1 (G.grid i).2 x

/-- The diagonal regular shell in the physical mode enumeration. Modes
outside the shell, in particular the terminal zeros, enter as zero
covariance with no diagonal inversion. -/
noncomputable def physicalTorusGridMatrix {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j) :
    Matrix (Fin G.modes) (Fin G.modes) ℂ :=
  let D := physicalNativeShellChart A
  let g := criticalComplexShells D (physicalShellRatio h) false j
  Matrix.diagonal fun i =>
    let w := (G.grid i).1
    let χ := (G.grid i).2
    if χ ∈ physicalTorusRegularModes Γ[T] (G.flavorTwist A w) D j then
      g w (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist A) (G.grid i))
    else 0

/-- Embedding the regular block in the physical grid gives exactly
the physical sampled shell matrix. -/
theorem physicalTorusGridMatrix_eq_grid {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j) :
    let D := physicalNativeShellChart A
    physicalTorusGridMatrix G A j h = finiteVolumeBBFGridCovariance Γ[T] (G.flavorTwist A)
      G.grid (criticalComplexShells D (physicalShellRatio h) false j) := by
  classical
  intro D
  unfold physicalTorusGridMatrix finiteVolumeBBFGridCovariance
  apply congrArg (fun v : Fin G.modes → ℂ => Matrix.diagonal v)
  funext i
  dsimp only
  split
  · rfl
  · rename_i hi
    let q := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist A) (G.grid i)
    have ho : q ∉ adaptedInfraredMomentumAnnulus D j := by
      simpa only [physicalTorusRegularModes, Finset.mem_filter, Finset.mem_univ, true_and,
        q, finiteVolumeBBFGridMomentum] using hi
    have hs : Function.support (criticalComplexShells D (physicalShellRatio h) false j (G.grid i).1) ⊆
        adaptedInfraredMomentumAnnulus D j :=
      jetWickAdaptedRunningMultiplier_support D j (G.grid i).1 _ _ _ false
    exact (Function.notMem_support.mp (fun hq => ho (hs hq))).symm

/-- A selected terminal relative momentum is still an external
generator. Its row and column of the regular contraction vanish. -/
theorem physicalTorusGridMatrix_at_terminalZero {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData) (j : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates j) (i : Fin G.modes)
    (hi : finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist A) (G.grid i) = 0) :
    ∀ k, physicalTorusGridMatrix G A j h i k = 0 ∧ physicalTorusGridMatrix G A j h k i = 0 := by
  classical
  let D := physicalNativeShellChart A
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hz : (G.grid i).2 ∉ physicalTorusRegularModes Γ[T] (G.flavorTwist A (G.grid i).1) D j := by
    apply physicalTorusRegularModes_excludes_inner
    change momentumNorm (D.A (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist A) (G.grid i))) <
      infraredScale D.shell j / 2
    rw [hi, map_zero]
    simpa [momentumNorm] using (half_pos hs)
  intro k
  by_cases hki : k = i
  · subst k
    simp [physicalTorusGridMatrix, Matrix.diagonal_apply, D, hz]
  · simp [physicalTorusGridMatrix, Matrix.diagonal_apply, hki, Ne.symm hki]

/-- On black and white jet coordinates, the regular physical pairing
is the spatial contraction of the physical grid matrix. -/
theorem physicalTorusPairing_eq_grid {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (l r : FiniteVolumeBBFGridLeg Γ[T]) :
    let D := physicalNativeShellChart A
    physicalTorusPairing Γ[T] (G.flavorTwist A) A j h
      ((jetBlackLabel l.1,l.2.1),l.2.2) ((jetWhiteLabel r.1,r.2.1),r.2.2) =
      finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist A)
        (criticalComplexShells D (physicalShellRatio h) false j) l r := by
  intro D
  rcases l with ⟨v,ml,x⟩
  rcases r with ⟨w,mr,y⟩
  fin_cases v <;> fin_cases w <;>
    simp [physicalTorusPairing, finiteVolumeBBFGridPairing, jetBlackLabel,
      jetWhiteLabel, infraredLabelFlavor, physicalTorusGaugeShell_eq_grid, D]

/-- A finite sum of physical ordered input words has the normalized
Berezin logarithm on the physical grid, with the same regular pairing
in each signed row. This includes the augmentation at each order. -/
theorem physicalTorusBerezinOrder_eq_gridLog {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    {n d : ℕ} {X I : Type*} [Fintype I] (leg : Fin n → FiniteVolumeBBFGridLeg Γ[T])
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (word : I → List X) (c : I → ℂ) (black : X → Bool) (b w : X → Fin n)
    (heven : ∀ i, Even (word i).length) (r : ℕ) :
    let τ := G.flavorTwist A
    let B := fun i k => finiteVolumeBBFGridBlack Γ[T] τ (leg i) (G.grid k)
    let W := fun i k => finiteVolumeBBFGridWhite Γ[T] τ (leg i) (G.grid k)
    let v := fun x => if black x then blackVector (b x) else whiteVector (w x)
    let V := ∑ i, c i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    let J : Matrix (Fin n) (Fin n) ℂ := fun x y =>
      physicalTorusPairing Γ[T] τ A j h
        ((jetBlackLabel (leg x).1,(leg x).2.1),(leg x).2.2)
        ((jetWhiteLabel (leg y).1,(leg y).2.1),(leg y).2.2)
    finiteVolumeBBFOrderPolynomial J word c black b w (ψ ∘ v) r =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        ((externalCovarianceFunctional (physicalTorusGridMatrix G A j h)).comp
          (ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prod ψ)).toLinearMap)
        V) (r + 1) := by
  intro τ B W v V J
  have hτ (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one A.shell.p (physicalTorusBoundary G)
      (fun x => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]) w x
  rw [physicalTorusGridMatrix_eq_grid]
  let D := physicalNativeShellChart A
  let g := criticalComplexShells D (physicalShellRatio h) false j
  have he : J = Matrix.of (fun x y => finiteVolumeBBFGridPairing Γ[T] τ g (leg x) (leg y)) := by
    ext x y
    exact physicalTorusPairing_eq_grid G A j h (leg x) (leg y)
  rw [he]
  exact finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_gridWords Γ[T] τ hτ g
    G.grid leg ψ V word c black b w heven rfl r

end TiltedIsing.Impl.RG.Packet3

