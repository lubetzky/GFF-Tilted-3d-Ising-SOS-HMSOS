-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedWeights
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import TiltedIsing.Impl.RG.RenormalizedTreeContraction
import Mathlib.Tactic

/-! # Exact quadratic coefficient of a sampled marked shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Select the two external grid coordinates, in black-then-white order. -/
@[expose] noncomputable def witnessEndpointSampledPairProbe
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (l : JetLeg × Q[Γ]) : GeneratorSpace 1 :=
  if l.1.1.val % 2 = 0 then
    Pi.single 0 (finiteVolumeBBFGridBlack Γ τ (finiteVolumeBBFSiteLeg Γ l) p₀)
  else Pi.single 1 (finiteVolumeBBFGridWhite Γ τ (finiteVolumeBBFSiteLeg Γ l) p₁)

/-- The degree-two determinant vanishes for equal colours. Its two
opposite-colour cases have opposite signs, with the black Fourier
factor always paired with the black probe. -/
theorem witnessEndpoint_sampledPairProbe_det
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (l : Fin 2 → JetLeg × Q[Γ]) :
    let black i := (l i).1.1.val % 2 = 0
    let B i := finiteVolumeBBFGridBlack Γ τ (finiteVolumeBBFSiteLeg Γ (l i)) p₀
    let W i := finiteVolumeBBFGridWhite Γ τ (finiteVolumeBBFSiteLeg Γ (l i)) p₁
    Matrix.det (witnessEndpointSampledPairProbe Γ τ p₀ p₁ ∘ l) =
      (if black 0 ∧ ¬ black 1 then B 0 * W 1 else 0) -
        (if ¬ black 0 ∧ black 1 then B 1 * W 0 else 0) := by
  intro black B W
  change (Matrix.of fun (i j : Fin 2) => witnessEndpointSampledPairProbe Γ τ p₀ p₁ (l i) j).det = _
  rw [Matrix.det_fin_two]
  dsimp only [black, B, W]
  by_cases h₀ : (l 0).1.1.val % 2 = 0 <;> by_cases h₁ : (l 1).1.1.val % 2 = 0 <;>
    simp [witnessEndpointSampledPairProbe, Matrix.of_apply, h₀, h₁, mul_comm]

private theorem topCoefficient_one_ιMulti_cast {k : ℕ} (hk : k = 2)
    (v : Fin k → GeneratorSpace 1) :
    topCoefficient 1 (ExteriorAlgebra.ιMulti ℂ k v) =
      Matrix.det (v ∘ Fin.cast hk.symm) := by
  subst k
  exact topCoefficient_ιMulti 1 v

private theorem topCoefficient_one_ιMulti_eq_zero {k : ℕ} (hk : k ≠ 2)
    (u : Fin k → GeneratorSpace 1) :
    topCoefficient 1 (ExteriorAlgebra.ιMulti ℂ k u) = 0 := by
  change (monomialBasis 1).repr _ Finset.univ = 0
  simp only [monomialBasis, Module.Basis.ExteriorAlgebra, Module.Basis.repr_reindex_apply]
  apply DirectSum.IsInternal.collectedBasis_repr_of_mem_ne
  · simpa using hk
  · exact ExteriorAlgebra.ιMulti_range ℂ k ⟨u, rfl⟩

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The quadratic readout of a single signed choice
of the sampled marked shell has exactly two retained slots. It uses
the same fast covariance minor and factorial summand as the sampled
log. The outgoing determinant carries the exterior order sign. -/
theorem witnessEndpoint_sampledQuadraticChoice_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (v : JetLeg × Q[Γ] → GeneratorSpace 1)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (root : Fin (r + 1)) (t : ℂ)
    (selection : Σ u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((u i).1.val + 2))) :
    let f i := (selection.1 i).1.val + 2
    let slot := jetKernelOneStepInputEnum f
    let coord j := finiteVolumeBBFSiteWordCoordinates Γ _ (selection.1 (slot.symm j).1).2
      (slot.symm j).2
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let role := firstTreeChoiceRole (black ∘ coord)
      ((Finset.univ.sigma selection.2).map slot.toEmbedding)ᶜ
    let k := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    let out (hb : firstTreeRoleCount role .fastWhite = q) (i : Fin k) :=
      coord (firstTreeBalancedRoleEnum role hb (Fin.natAdd (q + q) i))
    let coeff (hb : firstTreeRoleCount role .fastWhite = q) :=
      let σ := firstTreeBalancedRoleEnum role hb
      let b' (i : Fin q) := b (coord (σ (Fin.castAdd k (Fin.castAdd q i))))
      let w' (i : Fin q) := w (coord (σ (Fin.castAdd k (Fin.natAdd q i))))
      let forest := gaussianMarkedTreeCoefficient
        (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ) id id
        (renormalizedExternalVectors k) (C.submatrix b' w') (renormalizedExternalMonomial k)
      (∏ i, if i = root then mark (selection.1 i) else c (selection.1 i)) * forest * t ^ k
    topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l)
      c mark root selection) =
      if hk : k = 2 then
        if hb : firstTreeRoleCount role .fastWhite = q then
          coeff hb * (Matrix.of fun (i j : Fin 2) => v (out hb (Fin.cast hk.symm i)) j).det
        else 0
      else 0 := by
  intro f slot coord black role k q out coeff
  have hraw :
      witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l) c mark root selection =
        if k = 0 ∨ 2 * 1 < k then 0
        else if hb : firstTreeRoleCount role .fastWhite = q then
          coeff hb • ExteriorAlgebra.ιMulti ℂ k (v ∘ out hb)
        else 0 :=
    witnessEndpoint_sampledRetainedTerm_eq_rescaledSiteWedge Γ C b w v c mark root t selection
  rw [hraw]
  by_cases hk : k = 2
  · have hcap : ¬ (k = 0 ∨ 2 * 1 < k) := by omega
    rw [dite_eq_left hk, ite_eq_right hcap]
    by_cases hb : firstTreeRoleCount role .fastWhite = q
    · rw [dite_eq_left hb, dite_eq_left hb, map_smul, smul_eq_mul,
        topCoefficient_one_ιMulti_cast hk]
      rfl
    · rw [dite_eq_right hb, dite_eq_right hb, map_zero]
  · rw [dite_eq_right hk]
    by_cases hcap : k = 0 ∨ 2 * 1 < k
    · rw [ite_eq_left hcap, map_zero]
    · rw [ite_eq_right hcap]
      by_cases hb : firstTreeRoleCount role .fastWhite = q
      · rw [dite_eq_left hb, map_smul, topCoefficient_one_ιMulti_eq_zero hk, smul_zero]
      · rw [dite_eq_right hb, map_zero]

end TiltedIsing.Impl.Transfer
