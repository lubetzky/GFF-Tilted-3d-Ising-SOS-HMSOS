-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceTranslation

import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Topology.Compactness.Compact

/-! # Uniform control of the smooth opposite-node factor -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter Matrix Set
open scoped Matrix Topology

noncomputable section

private abbrev Hessian := Matrix (Fin 2) (Fin 2) ℝ

/-- The one-node reference symbol is jointly continuous in its matrix and torus data. -/
theorem freeSectorReferenceSymbol_continuous :
    Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (ℂ × ℂ) => freeSectorReferenceSymbol p.1 p.2) := by
  simp only [freeSectorReferenceSymbol, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h (i j : Fin 2) :
      Continuous (fun p : Hessian × (ℂ × ℂ) => p.1 i j) :=
    (continuous_apply_apply i j).comp continuous_fst
  fun_prop

private theorem continuousAt_referenceLogFactor (M : Hessian) (hM : M.PosDef)
    (z : Circle × Circle) (hz : z ≠ 1) :
    ContinuousAt (fun p : Hessian × (Circle × Circle) => freeSectorReferenceLogFactor p.1 p.2)
      (M, z) := by
  let g (p : Hessian × (Circle × Circle)) : Hessian × (ℂ × ℂ) :=
    (p.1, ((p.2.1 : ℂ), (p.2.2⁻¹ : Circle)))
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hg : Continuous g := continuous_fst.prodMk
    ((hc.comp continuous_snd.fst).prodMk (hc.comp continuous_snd.snd.inv))
  have h : freeSectorReferenceSymbol (g (M, z)).1 (g (M, z)).2 ≠ 0 := by
    intro h0
    have he := (freeSectorReferenceSymbol_eq_zero_iff hM
      ((z.1 : ℂ), (z.2⁻¹ : Circle)) z.1.norm_coe (z.2⁻¹).norm_coe).mp h0
    apply hz
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst he
    · have ht : z.2⁻¹ = 1 := Subtype.ext (congrArg Prod.snd he)
      simpa using congrArg Inv.inv ht
  exact ((freeSectorReferenceSymbol_continuous.comp hg).continuousAt.log h).div_const 2

/-- The angular Fourier chart is continuous. -/
theorem freeSectorMomentumPoint_continuous : Continuous freeSectorMomentumPoint :=
  (Circle.exp.continuous.comp continuous_fst).prodMk (Circle.exp.continuous.comp continuous_snd)

private theorem freeSector_nodePoints_ne (ρ : OpenDensitySimplex) :
    freeSectorMomentumPoint (freeFermiMomentum ρ) ≠ freeSectorMomentumPoint (-freeFermiMomentum ρ) := by
  intro h
  have he := congrArg (fun p : Circle × Circle => (p.1 : ℂ).im) h
  simp only [freeSectorMomentumPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    Prod.fst_neg, Real.sin_neg] at he
  have hp := Real.sin_pos_of_pos_of_lt_pi (Transfer.freeFermiMomentum_ranges ρ).1.1
    (Transfer.freeFermiMomentum_ranges ρ).1.2
  linarith only [hp, he]

/-- Over compact moving and reference densities, the reference factor centered at
the opposite node has uniformly small oscillation near either Fourier node. -/
theorem freeSector_reference_remote_oscillation (K : Set OpenDensitySimplex) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ ∈ K, ∀ σ ∈ K, ∀ q : ℝ × ℝ, ‖q‖ < r → ∀ positive : Bool,
      let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
      let M := freeSectorNodeHessian σ
      |freeSectorReferenceLogFactor M (freeSectorMomentumPoint (p + q) / freeSectorMomentumPoint (-p)) -
        freeSectorReferenceLogFactor M (freeSectorMomentumPoint p / freeSectorMomentumPoint (-p))| < ε := by
  let X := (OpenDensitySimplex × OpenDensitySimplex) × (ℝ × ℝ)
  let S : Set X := (K ×ˢ K) ×ˢ {0}
  have hh (positive : Bool) : ∃ r : ℝ, 0 < r ∧
      ∀ ρ ∈ K, ∀ σ ∈ K, ∀ q : ℝ × ℝ, ‖q‖ < r →
        let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
        let M := freeSectorNodeHessian σ
        |freeSectorReferenceLogFactor M (freeSectorMomentumPoint (p + q) / freeSectorMomentumPoint (-p)) -
          freeSectorReferenceLogFactor M (freeSectorMomentumPoint p / freeSectorMomentumPoint (-p))| < ε := by
    let p (x : X) := if positive then freeFermiMomentum x.1.1 else -freeFermiMomentum x.1.1
    let g (x : X) : Hessian × (Circle × Circle) :=
      (freeSectorNodeHessian x.1.2,
        freeSectorMomentumPoint (p x + x.2) / freeSectorMomentumPoint (-p x))
    let f (x : X) := freeSectorReferenceLogFactor (g x).1 (g x).2
    have hp : Continuous p := by
      cases positive
      · exact (Transfer.continuous_freeFermiMomentum.comp continuous_fst.fst).neg
      · exact Transfer.continuous_freeFermiMomentum.comp continuous_fst.fst
    have hg : Continuous g := (freeSectorNodeHessian_continuous.comp continuous_fst.snd).prodMk
      ((freeSectorMomentumPoint_continuous.comp (hp.add continuous_snd)).div' (freeSectorMomentumPoint_continuous.comp hp.neg))
    have hf (x : X) (hx : x ∈ S) : ContinuousAt f x := by
      have hxq : x.2 = 0 := hx.2
      have hRatio : (g x).2 ≠ 1 := by
        intro he
        have hz : freeSectorMomentumPoint (p x) = freeSectorMomentumPoint (-p x) := by
          apply div_eq_one.mp
          simpa only [g, hxq, add_zero] using he
        cases positive
        · exact (freeSector_nodePoints_ne x.1.1).symm (by simpa [p] using hz)
        · exact freeSector_nodePoints_ne x.1.1 (by simpa [p] using hz)
      have hc : ContinuousAt (fun y : Hessian × (Circle × Circle) =>
          freeSectorReferenceLogFactor y.1 y.2) (g x) :=
        continuousAt_referenceLogFactor _ (freeSectorNodeHessian_posDef x.1.2) _ hRatio
      exact hc.comp hg.continuousAt
    let V : Set X := {x | |f x - f (x.1, 0)| < ε}
    have hV (y : OpenDensitySimplex × OpenDensitySimplex) (hy : y ∈ K ×ˢ K) :
        V ∈ 𝓝 y ×ˢ 𝓝 (0 : ℝ × ℝ) := by
      rw [← nhds_prod_eq]
      have ha : ContinuousAt f (y, 0) := hf _ ⟨hy, rfl⟩
      have hb : ContinuousAt (fun x : X => f (x.1, 0)) (y, 0) := by
        have hc : Continuous (fun x : X => (x.1, (0 : ℝ × ℝ))) :=
          continuous_fst.prodMk continuous_const
        exact ha.comp_of_eq (hc.continuousAt (x := (y, 0))) rfl
      exact (ha.sub hb).abs.eventually_lt continuousAt_const (by simpa using hε)
    obtain ⟨U, hU, W, hW, hUW⟩ := Filter.mem_prod_iff.mp
      ((hK.prod hK).mem_nhdsSet_prod_of_forall hV)
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨r, hr, fun ρ hρ σ hσ q hq => ?_⟩
    have hU' : (ρ, σ) ∈ U := mem_of_mem_nhds
      (mem_nhdsSet_iff_forall.mp hU (ρ, σ) ⟨hρ, hσ⟩)
    have hW' : q ∈ W := hrW (by simpa [Metric.mem_ball, dist_zero_right] using hq)
    have h := hUW (show ((ρ, σ), q) ∈ U ×ˢ W from ⟨hU', hW'⟩)
    change |f ((ρ, σ), q) - f ((ρ, σ), 0)| < ε at h
    simpa [f, g, p] using h
  obtain ⟨r₁, h₁, hh₁⟩ := hh true
  obtain ⟨r₂, h₂, hh₂⟩ := hh false
  refine ⟨min r₁ r₂, lt_min h₁ h₂, fun ρ hρ σ hσ q hq positive => ?_⟩
  cases positive
  · exact hh₂ ρ hρ σ hσ q (hq.trans_le (min_le_right ..))
  · exact hh₁ ρ hρ σ hσ q (hq.trans_le (min_le_left ..))

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. At either node, the difference between
the moving logarithm and the two translated reference logarithms is uniformly
close to a constant after choosing the reference Hessian sufficiently close.
The compact density set and the tolerance precede the Hessian tolerance and spatial radius. The estimate
holds at every nonzero displacement in the resulting node neighborhoods. -/
theorem freeSector_nodalLogDifference_near_constant (K : Set OpenDensitySimplex)
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ ρ ∈ K, ∀ σ ∈ K,
      (∀ i j, |freeSectorNodeHessian ρ i j - freeSectorNodeHessian σ i j| ≤ δ) →
      ∀ (q : ℝ × ℝ), 0 < ‖q‖ → ‖q‖ < r → ∀ positive : Bool,
        let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
        let M := freeSectorNodeHessian σ
        |freeSectorNodalLogDifference ρ M (freeSectorMomentumPoint (p + q)) +
          freeSectorReferenceLogFactor M (freeSectorMomentumPoint p / freeSectorMomentumPoint (-p))| ≤
          ε := by
  obtain ⟨r₀, C, hr₀, hC, hlocal⟩ := freeSector_nodalLogDifference_add_remote_le K hK
  obtain ⟨r₁, hr₁, hremote⟩ := freeSector_reference_remote_oscillation K hK
    (show 0 < ε / 2 by positivity)
  let δ := ε / (4 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, min r₀ (min r₁ δ), hδ, lt_min hr₀ (lt_min hr₁ hδ), ?_⟩
  intro ρ hρ σ hσ hd q hq hr positive
  let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
  let M := freeSectorNodeHessian σ
  let z := freeSectorMomentumPoint (p + q)
  let a := freeSectorNodalLogDifference ρ M z
  let b := freeSectorReferenceLogFactor M (z / freeSectorMomentumPoint (-p))
  let b₀ := freeSectorReferenceLogFactor M (freeSectorMomentumPoint p / freeSectorMomentumPoint (-p))
  have hr₀' : ‖q‖ ≤ r₀ := (hr.trans_le (min_le_left ..)).le
  have hr₁' : ‖q‖ < r₁ := hr.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hqδ : ‖q‖ ≤ δ := (hr.trans_le ((min_le_right ..).trans (min_le_right ..))).le
  have h₁ : |a + b| ≤ ε / 2 := calc
    _ ≤ C * (‖q‖ + δ) := hlocal ρ hρ σ hσ δ hd q hq hr₀' positive
    _ ≤ C * (δ + δ) := mul_le_mul_of_nonneg_left (add_le_add_left hqδ _) hC.le
    _ = _ := by dsimp [δ]; field_simp [hC.ne']; ring
  have h₂ : |b - b₀| ≤ ε / 2 := (hremote ρ hρ σ hσ q hr₁' positive).le
  change |a + b₀| ≤ ε
  calc
    _ = |(a + b) - (b - b₀)| := by congr 1; ring
    _ ≤ |a + b| + |b - b₀| := abs_sub _ _
    _ ≤ ε := by linarith only [h₁, h₂]

end

end TiltedIsing.Impl.RG

end
