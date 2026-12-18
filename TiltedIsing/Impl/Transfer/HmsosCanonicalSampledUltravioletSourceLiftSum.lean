-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceLift
import Mathlib.Tactic

/-! # Summation of the source-factor correction over regular ultraviolet lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped BigOperators Classical

/-- After the common empty-source and finite-source cutoffs, replacing a
fixed torus source increment by its actual planar evaluation on each
coherent lift costs a winding factor. The kernel may be signed and the
bound uses the absolute weighted mass of the two marked increments.
The finite-source cutoff is chosen before the torus, source amplitude,
and lifted rows. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceIncrement_lift_tsum_difference_le_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (E : Finset CoefficientRgEdge) :
    ∃ N : ℕ, ∀ (Nempty : ℕ) (T : RGTorusShape) (_hT : T ∈ F.tori),
      max Nempty N ≤ (T.scale : ℕ) →
      ∀ {r : ℕ} (S : Finset (ForestPair (Fin (r + 1)))) (_hS : S ∈ wickSpanningTrees)
        (src dst : Fin S.toList.length → Fin (r + 1)),
        (∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2)) →
        ∀ (I : Type) (k : I → ℂ) (p : I → Fin (r + 1) → TorusFirstTreesPlanarInput),
          (∀ i v, (p i v).support.Nonempty) →
          ∀ (hi : ∀ i v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
              ((p i v).support : Set HexVertex))
            (root : Fin (r + 1)) (a : HexVertex),
            (∀ i, a ∈ (p i root).support) → a ∈ hmsosSampledUVSourceSupport E →
            ∀ (c : ℝ), 0 ≤ c → ∀ (A : CoefficientRgFiniteSource E),
              let site i v := (p i v).support.image Prod.fst
              let line i l := finsetPairDist torusFirstStepHexNorm (site i (src l)) (site i (dst l)) 0
              let diam i v := finsetDiam torusFirstStepHexNorm (site i v)
              let q i v := (p i v).project T (hi i v)
              let torus i (B : CoefficientRgFiniteSource E) := ∏ v, (q i v).elim
                (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E B))
                (fun e => Complex.exp (torusFirstStepProjectSources T E B e) - 1)
              let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
              let plane i (B : CoefficientRgFiniteSource E) := ∏ v,
                (p i v).sourceFactor Eₚ (B ∘ (Finset.equivMap _ E).symm)
              let ΔT i := torus i A - torus i 0
              let ΔP i := plane i A - plane i 0
              let cost i := (∏ l, Real.exp (c * Real.sqrt (line i l))) *
                ∏ v, Real.exp (c * Real.sqrt (diam i v))
              let mass i := cost i * ((‖ΔT i‖ + ‖ΔP i‖) * ‖k i‖)
              Summable mass →
                Summable (fun i => ‖ΔT i * k i‖) ∧ Summable (fun i => ‖ΔP i * k i‖) ∧
                Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant))) *
                  ‖(∑' i, ΔT i * k i) - ∑' i, ΔP i * k i‖ ≤ ∑' i, mass i := by
  obtain ⟨N, hN⟩ := hmsosSampledUVSourceSupport_cutoff F.shapeConstant F.shapeConstant_pos E
  refine ⟨N, ?_⟩
  intro Nempty T hT hcut r S hS src dst hends I k p hp hi root a ha ham c hc A
    site line diam q torus Eₚ plane ΔT ΔP cost mass hmass
  have hE := hN T ((le_max_right Nempty N).trans hcut)
  let rate := Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)))
  have hprod {J : Type} [Fintype J] (f : J → ℝ) (hf : ∀ j, 1 ≤ f j) :
      1 ≤ ∏ j, f j := by
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : J => (1 : ℝ)) (g := f)
        (fun _ _ => zero_le_one) (fun j _ => hf j))
  have hcost i : 1 ≤ cost i := by
    have hline : 1 ≤ ∏ l, Real.exp (c * Real.sqrt (line i l)) :=
      hprod _ (fun _ => Real.one_le_exp (mul_nonneg hc (Real.sqrt_nonneg _)))
    have hdiam : 1 ≤ ∏ v, Real.exp (c * Real.sqrt (diam i v)) :=
      hprod _ (fun _ => Real.one_le_exp (mul_nonneg hc (Real.sqrt_nonneg _)))
    simpa only [one_mul, cost] using mul_le_mul hline hdiam zero_le_one (zero_le_one.trans hline)
  have hle i : (‖ΔT i‖ + ‖ΔP i‖) * ‖k i‖ ≤ mass i := by
    exact le_mul_of_one_le_left (by positivity) (hcost i)
  have hTsum : Summable (fun i => ‖ΔT i * k i‖) := by
    refine hmass.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)).trans (hle i)
  have hPsum : Summable (fun i => ‖ΔP i * k i‖) := by
    refine hmass.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)).trans (hle i)
  have hpt i : rate * ‖(ΔT i - ΔP i) * k i‖ ≤ mass i := by
    have h := hmsosSampledUVSourceIncrement_lift_difference_le F T hT S hS src dst hends
      E A hE (p i) (hp i) (hi i) root a (ha i) ham c hc
    rw [norm_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hdiff : Summable (fun i => ‖(ΔT i - ΔP i) * k i‖) := by
    refine (hTsum.add hPsum).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    rw [sub_mul]
    exact norm_sub_le _ _
  refine ⟨hTsum, hPsum, ?_⟩
  rw [← hTsum.of_norm.tsum_sub hPsum.of_norm]
  simp_rw [← sub_mul]
  calc
    rate * ‖∑' i, (ΔT i - ΔP i) * k i‖
      ≤ rate * ∑' i, ‖(ΔT i - ΔP i) * k i‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hdiff) (Real.exp_pos _).le
    _ = ∑' i, rate * ‖(ΔT i - ΔP i) * k i‖ := tsum_mul_left.symm
    _ ≤ ∑' i, mass i := (hdiff.mul_left rate).tsum_le_tsum hpt hmass

end TiltedIsing.Impl.Transfer

end
