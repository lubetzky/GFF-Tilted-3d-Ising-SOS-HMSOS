-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedLiftReadout
public import TiltedIsing.Impl.RG.TorusFirstStepImageIdentification
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceMajorant
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceRoot
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRootComparison
import Mathlib.Tactic

/-! # Positive exterior degree in the signed regular-fibre comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- In a balanced exterior row the product of the boundary characters
depends only on the output periods relative to the first field. Each
black field carries the inverse character of a white field, so the
common output period contributes a factor of one (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVBalancedOutputPhase_eq_relative
    (T : RGTorusShape) (y : Fin 3 → ℂ) (m : ℕ)
    (colour : Fin (m + 2) → Bool)
    (hbal : (Finset.univ.filter (fun i => colour i = true)).card =
      (Finset.univ.filter (fun i => colour i = false)).card)
    (x : Fin (m + 2) → rgPeriodLattice T.basis) :
    (∏ i, torusFirstStepImageBoundaryCharacter T y (colour i) (x i)) =
      ∏ i, torusFirstStepImageTwist T y m colour i (x i.succ - x 0) := by
  let χ := (torusFirstStepOrientationCharacter y).compAddMonoidHom
    (torusFirstStepModeCoordinates.toAddMonoidHom.comp (rgPeriodLattice T.basis).subtype)
  let b := torusFirstStepImageBoundaryCharacter T y
  have hcancel : (∏ i, b (colour i) (x 0)) = 1 := by
    have hchar (i : Fin (m + 2)) :
        b (colour i) (x 0) = if colour i = true then (χ (x 0))⁻¹ else χ (x 0) := by
      have hdef : b (colour i) = if colour i then χ⁻¹ else χ := rfl
      rw [hdef]
      cases colour i
      · rfl
      · exact AddChar.inv_apply' χ (x 0)
    have hcounts : (Finset.univ.filter (fun i => ¬colour i = true)).card =
        (Finset.univ.filter (fun i => colour i = false)).card := by
      congr 1
    simp_rw [hchar]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcounts, hbal, ← mul_pow]
    simp [(χ.val_isUnit (x 0)).ne_zero]
  calc
    _ = (∏ i, b (colour i) (x i - x 0)) * ∏ i, b (colour i) (x 0) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => by
        rw [← AddChar.map_add_eq_mul, sub_add_cancel])
    _ = _ := by
      rw [hcancel, mul_one, Fin.prod_univ_succ]
      simp only [sub_self, AddChar.map_zero_eq_one, one_mul]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a regular history with retained fields, insert the physical centered
source product into the signed fibre comparison. The planar row ranges over
the independent absolute lifts of the inputs and outputs. The signed bare
coefficient is given in relative output coordinates. The root is fixed at a
labelled source occurrence, and the projected source majorant is the same on
all lifts.

The bound charges the bare periodic covariance discrepancy and the
spatially weighted source evaluation discrepancy. It is a one-history
bound given the absolute mass of the relative row
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularOutputRow_le_of_relativeMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) {r m : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hE : finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
      (T.scale : ℝ) / (12 * F.shapeConstant))
    (p : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hp : ∀ v, (p v).support.Nonempty)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (root : Fin (r + 1)) (f : E) (hf : torusFirstStepSourceEdge f.val ∈ (p root).edges)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ‖A‖ ≤ ρ) (c : ℝ) (hc : 0 ≤ c) (K : ℂ) :
    let Γ := rgPeriodLattice T.basis
    let I := (Fin (r + 1) → Γ) × (Fin (m + 1) → Γ)
    ∀ (k : I → ℂ), Summable (fun i => ‖k i‖) →
      let lift (i : I) v := hmsosSampledUVTranslateInput ((i.1 v - i.1 root : Γ).val) (p v)
      let site i v := (lift i v).support.image Prod.fst
      let line i l := finsetPairDist torusFirstStepHexNorm (site i (src l)) (site i (dst l)) 0
      let diam i v := finsetDiam torusFirstStepHexNorm (site i v)
      let cost i := (∏ l, Real.exp (c * Real.sqrt (line i l))) *
        ∏ v, Real.exp (c * Real.sqrt (diam i v))
      let M := hmsosSampledUVProjectedSourceMajorant T E ρ p hi
      let mass i := cost i * (M * ‖k i‖)
      Summable mass →
      let q v := (p v).project T (hi v)
      let torus (B : CoefficientRgFiniteSource E) := ∏ v, (q v).elim
        (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E B))
        (fun e => Complex.exp (torusFirstStepProjectSources T E B e) - 1)
      let row (d : (Fin (r + 1) → Γ) × (Fin (m + 2) → Γ)) :=
        hmsosSampledUVPlanarSourceIncrement E A
          (fun v => hmsosSampledUVTranslateInput (d.1 v).val (p v)) *
        k (fun v => d.1 v - d.2 0, fun j => d.2 j.succ - d.2 0)
      let rate := Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)))
      Summable (fun d => ‖row d‖) ∧
        rate * ‖(torus A - torus 0) * K - ∑' d, row d‖ ≤
          M * (rate * ‖K - ∑' i, k i‖) +
            (((r + 1 : ℕ) : ℝ) * E.card + 2) * ∑' i, mass i := by
  intro Γ I k hk lift site line diam cost M mass hm q torus row rate
  obtain ⟨hl, hproj, _, _⟩ :=
    hmsosSampledUVProjectedSourceMajorant_periodLifts T E ρ p hi
      (fun (i : I) v => i.1 v - i.1 root) (fun i => ‖k i‖) hk
  have hne (i : I) (v : Fin (r + 1)) : (lift i v).support.Nonempty := by
    unfold lift
    rw [sampledUVTranslateInput_support]
    exact (hp v).image _
  have hpin (i : I) : torusFirstStepSourceEdge f.val ∈ (lift i root).edges := by
    simpa only [lift, sub_self, AddSubgroup.coe_zero, sampledUVTranslateInput_zero] using hf
  obtain ⟨hsum, hread, _⟩ :=
    hmsosSampledUVPlanarOutputRow_period_tsum (m := m + 1) T E ρ hρ A hA p hi root k hk
  have hreg :=
    (hmsosSampledUVSignedRegularHistory_le_of_pinnedCovariance F T hT S hS src dst hends
      E A hE lift hne hl root f hpin ρ hρ hA c hc p hi hproj K k hk hm).2
  refine ⟨hsum, ?_⟩
  rw [show (∑' d, row d) = ∑' i : I,
      (∑' z : Γ, hmsosSampledUVPlanarSourceIncrement E A
        (fun v => hmsosSampledUVTranslateInput z.val (lift i v))) * k i from hread]
  exact hreg

end TiltedIsing.Impl.Transfer

end
