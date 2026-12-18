-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartRegularReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedNormalization
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartSeriesReadout

/-! # The outgoing rescaled chart reads the next prepared difference -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach

private theorem gaussianGeneratorMap_id_for_preparedChart (n : ℕ) :
    gaussianGeneratorMap (id : Fin n → Fin n) id = LinearMap.id := by
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro i
  rw [gaussianGeneratorMap, Module.Basis.constr_basis]
  by_cases hi : i.val < n
  · simp only [hi, dite_true, id_eq, LinearMap.id_apply, Pi.basisFun_apply]
    rfl
  · simp only [hi, dite_false, id_eq, LinearMap.id_apply, Pi.basisFun_apply]
    have he : (⟨n + (i.val - n), by omega⟩ : Fin (2 * n)) = i := by
      apply Fin.ext
      change n + (i.val - n) = i.val
      omega
    simpa only [whiteVector, he]

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- Move the next physical field division into the connected chart
orders before reading the actual next prepared moment. -/
theorem physicalT3RegularMoment_centeredPrepared_succ_eq_rescaledChart_of_normalized_sub
    (UV₀ UV₁ : Algebra G.modes) (j : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m cap f : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s cg : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s)
    (g : JetLeg × ((ℤ × ℤ) ⧸ Γ) → JetLeg × ((ℤ × ℤ) ⧸ Γ) → ℂ)
    (children : (r : ℕ) → (Fin (r + 1) → Bool) → Fin (r + 1) → SourcedBBFChild Γ)
    (wave : JetLeg → (ℤ × ℤ) ⧸ Γ → GeneratorSpace G.modes) :
    let P := G.projection (physicalNativeShellChart A) (j + 1)
    let ψ l x := P (wave l x)
    let Y (UV : Algebra G.modes) := physicalT3RegularMoment G A u UV j
    GrassmannEven (Y UV₀) → GrassmannEven (Y UV₁) →
    grassmannScalarPart G.modes (Y UV₀) ≠ 0 → grassmannScalarPart G.modes (Y UV₁) ≠ 0 →
    let order (z : ℂ) (r : ℕ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs z g (children r a)
    let z := 1 + KernelChart.z (u (j + 1)).1
    Summable (order 1) → Summable (order z) →
    let step (UV : Algebra G.modes) :=
      physicalT3PreparedStep G A u j (physicalT3HybridPreparedOf G A u j (Y UV))
    let normalize (Z : Algebra G.modes) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Z)⁻¹ • Z)
    normalize (step UV₁) - normalize (step UV₀) =
        sourcedJetChartPolynomial Γ e κ ρ (s / 2) f ψ (∑' r, order 1 r) →
    let prep (UV : Algebra G.modes) := physicalT3NativeRegularPrepared G A u UV (j + 1)
    ExteriorAlgebra.map P (prep UV₁) - ExteriorAlgebra.map P (prep UV₀) =
      sourcedJetChartPolynomial Γ e κ ρ (s / 2) f ψ (∑' r, order z r) := by
  intro P ψ Y hEven₀ hEven₁ hScalar₀ hScalar₁ order z hsum₁ hsumz step normalize hRead prep
  let t := physicalT3HybridFieldScale A u (j + 1)
  let F := diracScalarGeneratorMap (n := G.modes) t id id
  have hP : P.comp P = P := finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)
  have hψ (l : JetLeg) (x : (ℤ × ℤ) ⧸ Γ) : P (ψ l x) = ψ l x :=
    LinearMap.congr_fun hP (wave l x)
  have hField : (fun l x => P (F (ψ l x))) = fun l x => t • ψ l x := by
    funext l x
    simp only [F, diracScalarGeneratorMap, gaussianGeneratorMap_id_for_preparedChart, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul, hψ]
  have hRead' := physicalT3RegularMoment_centeredPrepared_succ_eq_chart_of_normalized_sub
    G A u UV₀ UV₁ j Γ e κ ρ (s / 2) f ψ (∑' r, order 1 r)
    hEven₀ hEven₁ hScalar₀ hScalar₁ hRead
  change ExteriorAlgebra.map P (prep UV₁) - ExteriorAlgebra.map P (prep UV₀) =
    sourcedJetChartPolynomial Γ e κ ρ (s / 2) f (fun l x => P (F (ψ l x))) (∑' r, order 1 r) at hRead'
  rw [hRead', hField, ← sourcedJetChartPolynomial_tsum Γ e κ ρ (s / 2) f _ _ hsum₁,
    ← sourcedJetChartPolynomial_tsum Γ e κ ρ (s / 2) f _ _ hsumz]
  refine tsum_congr fun r => ?_
  simp only [order, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (sourcedBBFGridOrderChart_polynomial_rescale Γ τ e κ ρ s cg hρ hs z t
    (physicalT3HybridFieldScale_succ_sq A u j) g (children r a) ψ).symm

end TiltedIsing.Impl.RG.Packet3
