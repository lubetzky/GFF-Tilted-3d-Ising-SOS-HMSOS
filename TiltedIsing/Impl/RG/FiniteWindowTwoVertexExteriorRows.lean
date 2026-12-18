-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoVertexRowExpansion
import Mathlib.Tactic

/-! # Two-vertex exterior-coordinate rows

The bilinear is expanded in the complete finite exterior basis before closure. This keeps
every ordered mode pair and every exterior degree, as required before the spatial marked-tree
identification (§5.7.1 [`sec:sharp-source-flow`]). The same-history jet formula is
the only jet identity supplied to the shell-level composition.
-/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The scalar expectation of one exterior insertion against the actual ordinary weight. -/
def packet9TwoVertexExteriorSingleWeight {n : ℕ} (C : Fin n → ℂ) (U V : Alg n) : ℂ :=
  scalarPart (partialWick C (expTrunc (substitute U) * substitute V))

/-- The scalar expectation of an ordered pair of exterior insertions against the ordinary weight. -/
def packet9TwoVertexExteriorPairWeight {n : ℕ} (C : Fin n → ℂ) (U V W : Alg n) : ℂ :=
  scalarPart (partialWick C
    (expTrunc (substitute U) * (substitute V * substitute W)))

/-- The normalized connected coefficient for two basis coordinates of the mixed two-slot jet. -/
def packet9TwoVertexExteriorConnectedCoefficient {n : ℕ} (C : Fin n → ℂ)
    (U : Alg n) (Z : ℂ) (s t : Finset (Fin (4 * n))) : ℂ :=
  packet9TwoVertexExteriorPairWeight C U (basis n s) (basis n t) / Z -
    (packet9TwoVertexExteriorSingleWeight C U (basis n s) / Z) *
      (packet9TwoVertexExteriorSingleWeight C U (basis n t) / Z)

private theorem packet9TwoVertex_fintype_sum_sub {α : Type*} [Fintype α]
    (f g : α → ℂ) : (∑ a : α, f a) - (∑ a : α, g a) =
      ∑ a : α, (f a - g a) := by
  classical
  exact (Finset.sum_sub_distrib (s := Finset.univ) (f := f) (g := g)).symm

/-- The bilinear connected closure is the finite sum over all exterior-coordinate pairs. -/
theorem packet9TwoVertexBilinearCumulant_expand {n : ℕ} (C : Fin n → ℂ)
    (U D₀ D₁ : Alg n) (hZ : scalarPart (partialWick C
      (expTrunc (substitute U))) ≠ 0) :
    packet9TwoVertexExteriorPairWeight C U D₀ D₁ /
        scalarPart (partialWick C (expTrunc (substitute U))) -
      (packet9TwoVertexExteriorSingleWeight C U D₀ /
          scalarPart (partialWick C (expTrunc (substitute U)))) *
        (packet9TwoVertexExteriorSingleWeight C U D₁ /
          scalarPart (partialWick C (expTrunc (substitute U)))) =
      ∑ s : Finset (Fin (4 * n)), ∑ t : Finset (Fin (4 * n)),
        ((basis n).repr D₀ s * (basis n).repr D₁ t) *
          packet9TwoVertexExteriorConnectedCoefficient C U
            (scalarPart (partialWick C (expTrunc (substitute U)))) s t := by
  classical
  let Z : ℂ := scalarPart (partialWick C (expTrunc (substitute U)))
  let E : Alg n →ₗ[ℂ] ℂ := (scalarPart : Alg n →ₗ[ℂ] ℂ) ∘ₗ partialWick C
  let X : Alg n := expTrunc (substitute U)
  have hD₀ : substitute D₀ =
      ∑ s : Finset (Fin (4 * n)), (basis n).repr D₀ s • substitute (basis n s) := by
    calc
      substitute D₀ = substitute (∑ s : Finset (Fin (4 * n)),
          (basis n).repr D₀ s • basis n s) := by
        congr 1
        exact (basis n).sum_repr D₀ |>.symm
      _ = _ := by simp only [map_sum, map_smul]
  have hD₁ : substitute D₁ =
      ∑ t : Finset (Fin (4 * n)), (basis n).repr D₁ t • substitute (basis n t) := by
    calc
      substitute D₁ = substitute (∑ t : Finset (Fin (4 * n)),
          (basis n).repr D₁ t • basis n t) := by
        congr 1
        exact (basis n).sum_repr D₁ |>.symm
      _ = _ := by simp only [map_sum, map_smul]
  have hpair : E (X * (substitute D₀ * substitute D₁)) =
      ∑ s : Finset (Fin (4 * n)), ∑ t : Finset (Fin (4 * n)),
        ((basis n).repr D₀ s * (basis n).repr D₁ t) *
          E (X * (substitute (basis n s) * substitute (basis n t))) := by
    conv_lhs => rw [hD₀, hD₁]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, map_smul,
      smul_mul_assoc, mul_smul_comm, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    ring
  have hsingle₀ : E (X * substitute D₀) =
      ∑ s : Finset (Fin (4 * n)), (basis n).repr D₀ s *
        E (X * substitute (basis n s)) := by
    conv_lhs => rw [hD₀]
    simp only [Finset.mul_sum, map_sum, map_smul, mul_smul_comm, smul_eq_mul]
  have hsingle₁ : E (X * substitute D₁) =
      ∑ t : Finset (Fin (4 * n)), (basis n).repr D₁ t *
        E (X * substitute (basis n t)) := by
    conv_lhs => rw [hD₁]
    simp only [Finset.mul_sum, map_sum, map_smul, mul_smul_comm, smul_eq_mul]
  change E (X * (substitute D₀ * substitute D₁)) / Z -
      (E (X * substitute D₀) / Z) * (E (X * substitute D₁) / Z) = _
  rw [hpair, hsingle₀, hsingle₁]
  simp only [packet9TwoVertexExteriorConnectedCoefficient,
    packet9TwoVertexExteriorPairWeight, packet9TwoVertexExteriorSingleWeight,
    E, X, Z]
  simp_rw [div_eq_mul_inv]
  let a : Finset (Fin (4 * n)) → ℂ := fun s => (basis n).repr D₀ s
  let b : Finset (Fin (4 * n)) → ℂ := fun t => (basis n).repr D₁ t
  let p : Finset (Fin (4 * n)) → Finset (Fin (4 * n)) → ℂ := fun s t =>
    E (X * (substitute (basis n s) * substitute (basis n t)))
  let q : Finset (Fin (4 * n)) → ℂ := fun s => E (X * substitute (basis n s))
  let r : Finset (Fin (4 * n)) → ℂ := fun t => E (X * substitute (basis n t))
  change (∑ s, ∑ t, a s * b t * p s t) * Z⁻¹ -
      ((∑ s, a s * q s) * Z⁻¹) * ((∑ t, b t * r t) * Z⁻¹) =
    ∑ s, ∑ t, a s * b t *
      (p s t * Z⁻¹ - (q s * Z⁻¹) * (r t * Z⁻¹))
  have hfirst : (∑ s, ∑ t, a s * b t * p s t) * Z⁻¹ =
      ∑ s, ∑ t, a s * b t * (p s t * Z⁻¹) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    ring
  have hsecond : ((∑ s, a s * q s) * Z⁻¹) * ((∑ t, b t * r t) * Z⁻¹) =
      ∑ s, ∑ t, a s * b t * ((q s * Z⁻¹) * (r t * Z⁻¹)) := by
    have hleft : (∑ s, a s * q s) * Z⁻¹ = ∑ s, a s * q s * Z⁻¹ := by
      rw [Finset.sum_mul]
    have hright : (∑ t, b t * r t) * Z⁻¹ = ∑ t, b t * r t * Z⁻¹ := by
      rw [Finset.sum_mul]
    calc
      _ = (∑ s, a s * q s * Z⁻¹) * (∑ t, b t * r t * Z⁻¹) := by
        rw [hleft, hright]
      _ = ∑ s, ∑ t, (a s * q s * Z⁻¹) * (b t * r t * Z⁻¹) :=
        Fintype.sum_mul_sum _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s hs
        apply Finset.sum_congr rfl
        intro t ht
        ring
  rw [hfirst, hsecond]
  rw [packet9TwoVertex_fintype_sum_sub]
  apply Finset.sum_congr rfl
  intro s hs
  rw [packet9TwoVertex_fintype_sum_sub]
  apply Finset.sum_congr rfl
  intro t ht
  ring

/-- One actual ordered mode row, with its one-block term and every exterior-coordinate
pair in the designated bilinear closure. -/
def packet9TwoVertexExteriorRowContribution (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) : ℂ :=
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let H := jointStop w
  let z := zAt w g j
  let A := entryHistory w g J r
  let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
      (logNormalized (A t j)) else logNormalized (A t j)
  let C := if j < H then P.shellCovariance c w.L j z else low w H
  let b := basis (irDim c w.L)
  let u := fun s t => b.coord s (U t)
  let D := fun i : Fin 2 =>
    ∑ s, (fderiv ℂ (u s) 0 (Pi.single i 1)) • b s
  let M := ∑ s, gmt20MixedDerivative (u s) • b s
  let Z := scalarPart (partialWick C (expTrunc (substitute (U 0))))
  scalarPart (partialWick C (expTrunc (substitute (U 0)) * substitute M)) / Z -
    (if j < H then scalarPart M else 0) +
    ∑ s : Finset (Fin (4 * irDim c w.L)),
      ∑ t : Finset (Fin (4 * irDim c w.L)),
        (b.repr (D 0) s * b.repr (D 1) t) *
          packet9TwoVertexExteriorConnectedCoefficient C (U 0) Z s t

/-- One integrated two-entry row equals its complete exterior-coordinate cumulant expansion. -/
theorem packet9TwoVertexIntegratedRowContribution_eq_exteriorRows (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    packet9TwoVertexIntegratedRowContribution w g J r j =
      packet9TwoVertexExteriorRowContribution w g J r j := by
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let H := jointStop w
  let z := zAt w g j
  let A := entryHistory w g J r
  let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
      (logNormalized (A t j)) else logNormalized (A t j)
  let C := if j < H then P.shellCovariance c w.L j z else low w H
  let b := basis (irDim c w.L)
  let u := fun s t => b.coord s (U t)
  let D := fun i : Fin 2 =>
    ∑ s, (fderiv ℂ (u s) 0 (Pi.single i 1)) • b s
  let M := ∑ s, gmt20MixedDerivative (u s) • b s
  let Z := scalarPart (partialWick C (expTrunc (substitute (U 0))))
  have hZ : Z ≠ 0 := by
    simpa [P, c, H, z, A, U, C, b, u, D, M, packet7C3IntegrateMarks] using
      packet9TwoVertexIntegratedMarks_ordinary_ne_zero_of_regular w g J r j hj hreg
  have hP193 := packet9TwoVertexBilinearCumulant_expand
    C (U 0) (D 0) (D 1) hZ
  rw [packet9TwoVertexIntegratedRowContribution_eq_p193 w g J r j hj hreg]
  dsimp only [packet9TwoVertexExteriorRowContribution]
  rw [← hP193]
  simp [packet9TwoVertexExteriorPairWeight, packet9TwoVertexExteriorSingleWeight,
    P, c, H, z, A, U, C, b, u, D, M, Z, packet7C3IntegrateMarks,
    map_sum, map_smul]
  ring

/-- The actual two-entry shell is the sum over ordered mode rows and all exterior-coordinate
pairs, assuming the same-history coordinate-jet identity once per ordered row. -/
theorem packet9TwoVertexAmplitudeShell_eq_exteriorRows_of_sameHistoryJets (w : Window)
    (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
    (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hjet : ∀ r : Fin 2 → PilotEntry w,
      Packet9SameHistoryTwoVertexJetFormula_of_scalarRegularity w g J r j hj) :
    gmt20MixedDerivative (fun t : Fin 2 → ℂ =>
      packet9PilotAmplitudeShell w g J j (fun i _ => t i)) =
      ∑ r : Fin 2 → PilotEntry w,
        packet9TwoVertexExteriorRowContribution w g J r j := by
  rw [packet9TwoVertexAmplitudeShell_rows_of_sameHistoryJets w g J j hj hreg hjet]
  apply Finset.sum_congr rfl
  intro r hr
  exact packet9TwoVertexIntegratedRowContribution_eq_exteriorRows w g J r j hj hreg

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
