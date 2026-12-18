-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensitySpatialVertices
public import TiltedIsing.Impl.RG.ReferenceDensityIntegratedCumulant
import Mathlib.Order.Sum.Order
import Mathlib.Tactic

/-! # Independent torus position integrals at every labelled vertex -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Coordinates of the position polynomial are continuous, including
at coincident sites. -/
theorem referenceDensitySpatialDensity_linear_continuous
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (read : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ] ℂ) :
    Continuous (fun x => read (referenceDensitySpatialDensity L hL N ω x)) := by
  simp only [referenceDensitySpatialDensity, map_sum, map_smul, smul_eq_mul]
  exact continuous_finsetSum _ fun p _ =>
    (referenceDensityTorusCharacter_continuous L p).mul continuous_const

/-- Every scalar coordinate of the product of two density insertions is continuous. -/
theorem referenceDensitySpatialDensity_mul_linear_continuous
    (L : ℝ) (hL : 0 < L) (N : ℕ) (a b : Bool)
    (read : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ] ℂ) :
    Continuous (fun xy : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L =>
      read (referenceDensitySpatialDensity L hL N a xy.1 *
        referenceDensitySpatialDensity L hL N b xy.2)) := by
  simp only [referenceDensitySpatialDensity, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
    ((referenceDensityTorusCharacter_continuous L p).comp continuous_snd).mul
      (((referenceDensityTorusCharacter_continuous L q).comp continuous_fst).mul continuous_const)

/-- Product coordinate space of a bare vertex, with two sites for each
interaction and a single site for each source. -/
@[expose] def ReferenceDensityVertexPositions (G : Type*) {r m : ℕ} :
    (Fin r ⊕ₗ Fin m) → Type _ :=
  Sum.elim (fun _ => G × G) (fun _ => G)

instance {G : Type*} [MeasurableSpace G] {r m : ℕ} (i : Fin r ⊕ₗ Fin m) :
    MeasurableSpace (ReferenceDensityVertexPositions G i) := by
  change Fin r ⊕ Fin m at i
  cases i with
  | inl i => exact inferInstanceAs (MeasurableSpace (G × G))
  | inr i => exact inferInstanceAs (MeasurableSpace G)

/-- The independent Haar measure at all sites of a bare vertex. -/
@[expose] noncomputable def referenceDensityVertexMeasure
    {G : Type*} [MeasurableSpace G] (μ : Measure G) {r m : ℕ}
    (i : Fin r ⊕ₗ Fin m) :
    Measure (ReferenceDensityVertexPositions G i) := by
  change Fin r ⊕ Fin m at i
  cases i with
  | inl i => exact μ.prod μ
  | inr i => exact μ

instance {G : Type*} [MeasurableSpace G] (μ : Measure G) [SigmaFinite μ] {r m : ℕ}
    (i : Fin r ⊕ₗ Fin m) : SigmaFinite (referenceDensityVertexMeasure μ i) := by
  change Fin r ⊕ Fin m at i
  cases i with
  | inl i => exact inferInstanceAs (SigmaFinite (μ.prod μ))
  | inr i => exact inferInstanceAs (SigmaFinite μ)

/-- Potential- or test-weighted density word on one independent vertex. -/
@[expose] noncomputable def referenceDensityTestedVertex
    {r m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ)
    (i : Fin r ⊕ₗ Fin m) :
    ReferenceDensityVertexPositions (ReferenceUVSquareTorus L) i →
      Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) := by
  change Fin r ⊕ Fin m at i
  cases i with
  | inl i =>
    exact fun xy : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L =>
      v (xy.1 - xy.2) • (referenceDensitySpatialDensity L hL N true xy.1 *
        referenceDensitySpatialDensity L hL N false xy.2)
  | inr j =>
    exact fun x : ReferenceUVSquareTorus L => referenceDensityTorusCharacter L (-p j) x •
      referenceDensitySpatialDensity L hL N (χ j) x

/-- Integrating the weighted torus density words vertex by vertex
gives the connected cumulant of the exact Fourier vertices. The
source word has one torus area for each Fourier test. -/
theorem referenceDensityTestedVertexCumulant_integral
    {r m : ℕ} (L : ℝ) (hL : 0 < L) [Fact (0 < L)] (N : ℕ)
    (E : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ] ℂ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) :
    let G := ReferenceUVSquareTorus L
    let A := Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))
    let μ := referenceDensityVertexMeasure (r := r) (m := m) (volume : Measure G)
    let W := referenceDensityTestedVertex (r := r) L hL N v χ p
    (∫ x, firstSourceCumulantMultilinear E (fun i => W i (x i)) ∂Measure.pi μ) =
      ((L : ℂ)^2)^m * firstSourceCumulantMultilinear (V := Fin r ⊕ₗ Fin m) E
        (Sum.elim (fun _ : Fin r => referenceDensityTorusInteraction L hL N 1
          (fun q => ∫ z, v z * referenceDensityTorusCharacter L q z))
          (fun j => referenceDensityTorusDensityFourier L hL N (χ j) (p j))) := by
  intro G A μ W
  let w : Fin r ⊕ₗ Fin m → A :=
    Sum.elim (fun _ => referenceDensityTorusInteraction L hL N 1
      (fun q => ∫ z, v z * referenceDensityTorusCharacter L q z))
      (fun j => referenceDensityTorusDensityFourier L hL N (χ j) (p j))
  let d : Fin r ⊕ₗ Fin m → ℂ := Sum.elim (fun _ => 1) (fun _ => (L : ℂ)^2)
  let b := monomialBasis (Fintype.card (ReferenceDensityTorusFieldMode L hL N))
  have hread (i : Fin r ⊕ₗ Fin m) (read : A →ₗ[ℂ] ℂ) :
      Integrable (fun x => read (W i x)) (μ i) ∧
      (∫ x, read (W i x) ∂μ i) = read (d i • w i) := by
    change Fin r ⊕ Fin m at i
    cases i with
    | inl i =>
      let g (xy : G × G) := read (v (xy.1 - xy.2) •
        (referenceDensitySpatialDensity L hL N true xy.1 *
          referenceDensitySpatialDensity L hL N false xy.2))
      change Integrable g ((volume : Measure G).prod volume) ∧
        (∫ xy, g xy ∂(volume : Measure G).prod volume) = read (1 • w (Sum.inl i))
      dsimp only [G, g, w, Sum.elim_inl, one_smul]
      simp only [map_smul, smul_eq_mul]
      constructor
      · have hc : Continuous (fun xy : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L =>
            v (xy.1 - xy.2) * read (referenceDensitySpatialDensity L hL N true xy.1 *
              referenceDensitySpatialDensity L hL N false xy.2)) :=
          (hv.comp (continuous_fst.sub continuous_snd)).mul
            (referenceDensitySpatialDensity_mul_linear_continuous L hL N true false read)
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · rw [one_mul, ← Measure.volume_eq_prod]
        exact referenceDensitySpatialInteraction_eq_fourier L hL N v hv read
    | inr j =>
      let g (x : G) := read (referenceDensityTorusCharacter L (-p j) x •
        referenceDensitySpatialDensity L hL N (χ j) x)
      change Integrable g (volume : Measure G) ∧
        (∫ x, g x ∂(volume : Measure G)) = read ((L : ℂ)^2 • w (Sum.inr j))
      dsimp only [G, g, w, Sum.elim_inr]
      simp only [map_smul, smul_eq_mul]
      constructor
      · have hc : Continuous (fun x : ReferenceUVSquareTorus L =>
            referenceDensityTorusCharacter L (-p j) x * read (referenceDensitySpatialDensity L hL N (χ j) x)) :=
          (referenceDensityTorusCharacter_continuous L (-p j)).mul
            (referenceDensitySpatialDensity_linear_continuous L hL N (χ j) read)
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact referenceDensitySpatialDensity_integral_character L hL N (χ j) (p j) read
  rw [referenceDensityCumulant_integral_pi b E μ W (fun i => d i • w i)
    (fun i j => (hread i (b.coord j)).1) (fun i j => (hread i (b.coord j)).2)]
  rw [MultilinearMap.map_smul_univ]
  have hd : (∏ i, d i) = ((L : ℂ)^2)^m := by
    change (∏ i : Fin r ⊕ Fin m, Sum.elim (fun _ => 1) (fun _ => (L : ℂ)^2) i) = _
    rw [Fintype.prod_sum_type]
    simp
  rw [hd]
  rfl

end TiltedIsing.Impl.RG
